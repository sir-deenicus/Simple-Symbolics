module SimpleSymbolics.Tests.PhysicalVocabularyTests

open Expecto
open FsCheck.FSharp
open MathNet.Numerics
open MathNet.Symbolics
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private run env source =
    match parse env source with
    | Ok expr -> eval env expr
    | Error error -> failtestf "Cannot parse %s: %s" source error

// Expected scales are independent of the unit registry.
let private aliases =
    [ "mile", "ft", 5280, 1
      "yard", "ft", 3, 1
      "calorie", "J", 523, 125
      "kcal", "J", 4184, 1
      "kWh", "J", 3600000, 1
      "bp", "bits", 2, 1
      "KiB", "byte", 1024, 1
      "B", "bits", 8, 1 ]

let private conversionCases = gen {
    let! amount = Gen.choose(-100, 100)
    let! alias, basis, numerator, denominator = Gen.elements aliases
    return amount, alias, basis, numerator, denominator
}

[<Tests>]
let tests =
    testList "Physical vocabulary" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "named units convert by their independently specified scales"
            (Prop.forAll (Arb.fromGen conversionCases) (fun (amount, alias, basis, numerator, denominator) ->
                let expected = BigRational.FromInt(amount * numerator) / BigRational.FromInt denominator
                match run (Env.Create()) $"{amount} {alias} : {basis}" with
                | ForcedUnitExpression(value, _, _) -> value = Expression.FromRational expected
                | _ -> false))

        testCase "flops has a rate dimension and Kibp stays custom" <| fun _ ->
            let env = Env.Create()
            match run env "1 flop", run env "1 flops" with
            | UnitExpression count, UnitExpression rate ->
                Expect.notEqual count.Unit rate.Unit "a computation rate differs from a count"
            | result -> failtestf "Expected two quantities, got %A" result
            run env "1 Kibp" |> ignore
            Expect.isTrue (env.CurrentCustomUnits |> Seq.contains "Kibp") "binary prefixes do not apply to base pairs"

        testCase "named targets and volume use their canonical labels" <| fun _ ->
            let env = Env.Create()
            for input, expected in ["1 kWh : kWh", "1 kWh (Energy)"; "1 kcal : kcal", "1 kcal (Energy)"; "1 flops : flops", "1 flops (ComputationRate)"; "1 L : L", "1 L (Volume)"; "60 s : minute", "1 minute (Time)"; "1 kWh : kW*hr", "1 kW*hr (Energy)"; "7.5 m/s : km/hr", "27 km/hr"] do
                Expect.equal ((run env input).PrettyPrint()) expected input
    ]
