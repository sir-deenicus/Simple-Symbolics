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
    [ "mile", "ft", 5280I, 1I
      "yard", "ft", 3I, 1I
      "calorie", "J", 523I, 125I
      "kcal", "J", 4184I, 1I
      "kWh", "J", 3600000I, 1I
      "bp", "bits", 2I, 1I
      "KiB", "byte", 1024I, 1I
      "B", "bits", 8I, 1I
      "gallon", "L", 473176473I, 125000000I
      "cup", "L", 473176473I, 2000000000I
      "floz", "L", 473176473I, 16000000000I
      "teaspoon", "L", 473176473I, 96000000000I
      "tablespoon", "L", 473176473I, 32000000000I
      "tonne", "kg", 1000I, 1I
      "pound", "lb", 1I, 1I
      "ounce", "lb", 1I, 16I
      "min", "s", 60I, 1I
      "h", "s", 3600I, 1I
      "sec", "s", 1I, 1I
      "kelvin", "K", 1I, 1I
      "ampere", "A", 1I, 1I ]

// Prefix scales as exponents of ten; a word prefix joins a unit word and a symbol prefix a unit symbol.
let private prefixes =
    [ "giga", "G", 9; "mega", "M", 6; "kilo", "k", 3; "centi", "c", -2; "milli", "m", -3; "micro", "u", -6
      "nano", "n", -9; "pico", "p", -12; "tera", "T", 12; "peta", "P", 15; "exa", "E", 18 ]

let private unitNames =
    [ "gram", "g"; "meter", "m"; "second", "s"; "liter", "L"; "ampere", "A"; "volt", "V"; "kelvin", "K"
      "joules", "J"; "watt", "W" ]

let private prefixCases = gen {
    let! amount = Gen.choose(-100, 100)
    let! word, symbol, exponent = Gen.elements prefixes
    let! unitWord, unitSymbol = Gen.elements unitNames
    let! chooseWords = Gen.elements [false; true]
    // Use picometer because pm after a whole number is clock syntax.
    let isPicometre = symbol = "p" && unitSymbol = "m"
    // The symbols T, P and E join only g, m, s, J and W, so other units take these prefixes as words.
    let useWords =
        chooseWords || isPicometre
        || (List.contains symbol ["T"; "P"; "E"] && not (List.contains unitSymbol ["g"; "m"; "s"; "J"; "W"]))
    let spelling = if useWords then word + unitWord else symbol + unitSymbol
    return amount, spelling, (if useWords then unitWord else unitSymbol), exponent
}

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
                let expected = BigRational.FromBigInt(bigint amount * numerator) / BigRational.FromBigInt denominator
                match run (Env.Create()) $"{amount} {alias} : {basis}" with
                | ForcedUnitExpression(value, _, _) -> value = Expression.FromRational expected
                | _ -> false))

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "an SI prefix scales its unit by the matching power of ten"
            (Prop.forAll (Arb.fromGen prefixCases) (fun (amount, spelling, unit, exponent) ->
                let scale = BigRational.Pow(BigRational.FromInt 10, exponent)
                match run (Env.Create()) $"{amount} {spelling} : {unit}" with
                | ForcedUnitExpression(value, _, _) -> value = Expression.FromRational (BigRational.FromInt amount * scale)
                | _ -> false))

        testCase "flops has a rate dimension; Kibp, pins and petals stay custom" <| fun _ ->
            let env = Env.Create()
            match run env "1 flop", run env "1 flops" with
            | UnitExpression count, UnitExpression rate ->
                Expect.notEqual count.Unit rate.Unit "a computation rate differs from a count"
            | result -> failtestf "Expected two quantities, got %A" result
            run env "1 Kibp" |> ignore
            Expect.isTrue (env.CurrentCustomUnits |> Seq.contains "Kibp") "binary prefixes do not apply to base pairs"
            run env "3 pins" |> ignore
            run env "2 petals" |> ignore
            run env "3 TVs" |> ignore
            run env "3 EVs" |> ignore
            for custom in ["pins"; "petals"; "TVs"; "EVs"] do
                Expect.isTrue (env.CurrentCustomUnits |> Seq.contains custom) $"{custom} is not a prefixed unit"

        testCase "a declared unit beats a generated prefixed name, and prefixes still convert" <| fun _ ->
            let env = Env.Create()
            run env "defunit: pm" |> ignore
            run env "3 pm" |> ignore
            match run env "3 nm : m" with
            | ForcedUnitExpression(value, _, _) ->
                Expect.equal value (Expression.FromRational (BigRational.FromInt 3 * BigRational.Pow(BigRational.FromInt 10, -9))) "nano converts"
            | result -> failtestf "Expected a conversion, got %A" result
            Expect.equal ((run env "3 pm").PrettyPrint()) "3 pm" "pm is the declared unit"

        testCase "named targets and volume use their canonical labels" <| fun _ ->
            let env = Env.Create()
            for input, expected in
                ["1 kWh : kWh", "1 kWh (Energy)"; "1 kcal : kcal", "1 kcal (Energy)"; "1 flops : flops", "1 flops (ComputationRate)"
                 "1 L : L", "1 L (Volume)"; "60 s : minute", "1 minute (Time)"; "1 min : s", "60 s (Time)"
                 "1 V : V", "1 V (Voltage)"; "1 V : mV", "1000 mV (Voltage)"; "1 V * 1 coulomb : J", "1 J (Energy)"
                 "1 kWh : kW*hr", "1 kW*hr (Energy)"; "7.5 m/s : km/hr", "27 km/hr"; "5 W : W", "5 W (Power)"
                 "2 km : kilometer", "2 km (Length)"; "3000 g : kilogram", "3 kg (Mass)"
                 "2 gigabytes : megabytes", "2000 megabytes (Information)"; "5 gigawatts : megawatt", "5000 megawatt (Power)"
                 "2 gigabytes/s : megabytes/s", "2000 megabytes/s"; "1 m : ft", "3.281 ft (Length)"] do
                Expect.equal ((run env input).PrettyPrint()) expected input
    ]
