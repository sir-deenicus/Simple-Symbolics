module SimpleSymbolics.Tests.UnitNameTests

open Expecto
open FsCheck.FSharp
open MathNet.Numerics
open MathNet.Symbolics
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private evaluate env text = parseIn env text |> eval env

let private pairsAndCoefficients = gen {
    // These pairs are independent of the inflector used by the parser.
    let! singular, plural =
        Gen.elements ["glass", "glasses"; "person", "people"; "box", "boxes"
                      "party", "parties"; "index", "indices"]
    let! first = Gen.choose(1, 100)
    let! second = Gen.choose(1, 100)
    let! denominator = Gen.choose(1, 20)
    return singular, plural, first, second, denominator
}

[<Tests>]
let tests =
    testList "Unit names" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "singular and plural introductions share the first spelling in both orders"
            (Prop.forAll (Arb.fromGen pairsAndCoefficients) (fun (singular, plural, first, second, denominator) ->
                let expected =
                    BigRational.FromBigInt(bigint (first + second)) /
                    BigRational.FromBigInt(bigint denominator)
                [singular, plural; plural, singular]
                |> List.forall (fun (introduced, later) ->
                    let input = $"({first} {introduced}) / {denominator} + ({second} {later}) / {denominator}"
                    match evaluate (Env.Create()) input with
                    | UnitExpression value ->
                        value.Quantity = Expression.FromRational expected &&
                        value.Unit = (Units.Units introduced).Unit
                    | _ -> false)))

        testCase "explicit exact spellings remain distinct custom dimensions" <| fun _ ->
            let env = Env.Create()
            evaluate env "defunit:glass" |> ignore
            evaluate env "defunit:glasses" |> ignore
            match evaluate env "1 glass + 1 glasses" with
            | EvaluationError _ -> ()
            | result -> failtestf "Exact declarations were merged: %A" result

        testCase "one-letter built-ins require exact names during inflection" <| fun _ ->
            let env = Env.Create()
            match evaluate env "1 s", evaluate env "1 ms" with
            | UnitExpression seconds, UnitExpression unknown ->
                Expect.equal seconds.Unit Units.sec.Unit "s remains the exact second alias"
                Expect.equal unknown.Unit (Units.Units "ms").Unit "ms keeps its custom dimension"
                Expect.notEqual unknown.Unit Units.meter.Unit "inflection cannot infer m from ms"
            | result -> failtestf "Expected second and custom ms quantities, got %A" result
    ]
