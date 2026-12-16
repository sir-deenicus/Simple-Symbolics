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

// The thirteen literal unit letters listed in revision 2 of the design, independent of the declarations.
let private expectedUnitLetters = Map [ "g", Units.gram; "h", Units.hr; "l", Units.liter; "m", Units.meter; "s", Units.sec; "A", Units.amps; "B", Units.bytes; "J", Units.J; "K", Units.K; "L", Units.liter; "N", Units.N; "V", Units.volt; "W", Units.W ]

let private registry = dict allUnits

// Prefixed and bare names whose typed plural the registry lacks, so only the singular probe can resolve it.
// A symbol's plural adds a literal s, and a word's plural comes from the fixed English pairs below. The symbol
// bases omit s, because Humanizer does not singularize a final ss (kss), and kgoe, mtoe and calorie, which
// Humanizer singularizes wrongly (kgo, calory). The calculator reads 1 pm as a time of day, so pm is left out.
let private unregisteredPlurals =
    let join prefixes pairs =
        [ for prefix in "" :: prefixes do
              for singular, plural in pairs -> prefix + singular, prefix + plural ]
    let symbols =
        join
            ["G"; "M"; "k"; "c"; "m"; "u"; "n"; "p"; "T"; "P"; "E"; "Ki"; "Mi"; "Gi"; "Ti"; "Pi"; "Ei"]
            ([ "g"; "m"; "L"; "l"; "N"; "J"; "W"; "Wh"; "A"; "K"; "V"; "B"; "eV"; "bp"; "yr"; "sec"; "lb"; "ft"
               "oz"; "hr"; "min"; "kcal"; "au"; "ly"; "btu"; "floz"; "tsp"; "tbsp" ]
             |> List.map (fun symbol -> symbol, symbol + "s"))
    let words =
        join
            ["giga"; "mega"; "kilo"; "centi"; "milli"; "micro"; "nano"; "pico"; "tera"; "peta"; "exa"]
            [ "watt", "watts"; "ampere", "amperes"; "amp", "amps"; "kelvin", "kelvins"; "volt", "volts"
              "coulomb", "coulombs"; "parsec", "parsecs"; "year", "years"; "mile", "miles"; "yard", "yards"
              "hour", "hours"; "day", "days"; "week", "weeks"; "month", "months"; "gallon", "gallons"
              "cup", "cups"; "teaspoon", "teaspoons"; "tablespoon", "tablespoons"; "ounce", "ounces"
              "pound", "pounds" ]
    symbols @ words
    |> List.filter (fun (singular, plural) ->
        singular.Length > 1 && singular <> "pm" && registry.ContainsKey singular && not (registry.ContainsKey plural))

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
            match evaluate env "1 s", evaluate env "1 ls" with
            | UnitExpression seconds, UnitExpression unknown ->
                Expect.equal seconds.Unit Units.sec.Unit "s remains the exact second alias"
                Expect.equal unknown.Unit (Units.Units "ls").Unit "ls keeps its custom dimension"
                Expect.notEqual unknown.Unit Units.liter.Unit "inflection cannot infer l from ls"
            | result -> failtestf "Expected second and custom ls quantities, got %A" result

        testCase "bare ASCII letters stay symbolic while 1 <letter> resolves unit or custom names" <| fun _ ->
            for letter in List.map string (['a'..'z'] @ ['A'..'Z']) do
                match evaluate (Env.Create()) letter with
                | PureExpression e when e = Expression.Symbol letter -> ()
                | result -> failtestf "Bare letter %s should be a variable, got %A" letter result
                let actualUnit = evaluate (Env.Create()) ("1 " + letter)
                match Map.tryFind letter expectedUnitLetters, actualUnit with
                | Some expected, UnitExpression u ->
                    Expect.equal u.Quantity expected.Quantity (sprintf "1 %s quantity" letter)
                    Expect.equal u.Unit expected.Unit (sprintf "1 %s unit" letter)
                | None, UnitExpression u ->
                    Expect.equal u.Quantity 1Q (sprintf "1 %s quantity" letter)
                    Expect.equal u.Unit (Units.Units letter).Unit (sprintf "1 %s custom unit" letter)
                | _, result -> failtestf "1 %s should be a quantity, got %A" letter result


        testCase "every unregistered typed plural of a complete symbol or unit word names the singular's unit" <| fun _ ->
            let failures =
                unregisteredPlurals
                |> List.choose (fun (singular, plural) ->
                    match evaluate (Env.Create()) $"1 {singular}", evaluate (Env.Create()) $"1 {plural}" with
                    | UnitExpression expected, UnitExpression actual
                        when actual.Quantity = expected.Quantity && actual.Unit = expected.Unit -> None
                    | expected, actual -> Some $"{plural} (singular {singular}): expected %A{expected}, got %A{actual}")
            if not failures.IsEmpty then
                failtestf "%d of %d plurals missed the singular's unit:\n%s"
                    failures.Length unregisteredPlurals.Length (String.concat "\n" failures)

        // The letter loop covers a fresh k; this case covers custom precedence on the plural probe.
        testCase "a declared custom ks is reachable from k" <| fun _ ->
            let env = Env.Create()
            evaluate env "defunit: ks" |> ignore
            match evaluate env "1 k" with
            | UnitExpression value -> Expect.equal value.Unit (Units.Units "ks").Unit "k reaches the custom ks"
            | result -> failtestf "Expected a custom ks quantity, got %A" result

        testCase "a literal custom key wins before singularization" <| fun _ ->
            let env = Env.Create()
            evaluate env "defunit: kms" |> ignore
            match evaluate env "1 kms" with
            | UnitExpression value -> Expect.equal value.Unit (Units.Units "kms").Unit "kms stays the custom kms"
            | result -> failtestf "Expected a custom kms quantity, got %A" result

        testCase "a singular unit word reaches a registered generated plural" <| fun _ ->
            match evaluate (Env.Create()) "1 kilojoule : J" with
            | ForcedUnitExpression(value, _, _) -> Expect.equal value 1000Q "a kilojoule is 1000 J"
            | result -> failtestf "Expected a conversion, got %A" result
    ]
