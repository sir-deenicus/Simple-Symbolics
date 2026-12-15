module SimpleSymbolics.Tests.ListFunctionTests

open System
open System.Threading
open Expecto
open FsCheck.FSharp
open SimpleSymbolics.MathLang.Eval
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

let private run env source =
    match parseStatement env source with
    | Ok statement -> eval env statement
    | Error error -> failtestf "%s did not parse: %s" source error.Message

let private printed env source =
    match run env source with
    | EvaluationError message -> failtestf "%s failed: %s" source message
    | result -> result.PrettyPrint()

let private errorFrom env source =
    match run env source with
    | EvaluationError message -> message
    | result -> failtestf "%s gave %s, expected an error" source (result.PrettyPrint())

let private session setup =
    let now = DateTimeOffset(2026, 12, 15, 12, 0, 0, TimeSpan.Zero)
    let env = Env.Create((fun () -> now), TimeZoneInfo.Utc, Timeout.InfiniteTimeSpan)
    for source in setup do
        printed env source |> ignore
    env

let private expectValue env source expected =
    Expect.equal (printed env source) expected source

let private listText values =
    values |> List.map string |> String.concat "; " |> sprintf "[%s]"

let private samples = gen {
    let! count = Gen.choose (0, 6)
    let! entries = Gen.listOfLength count (Gen.choose (-5, 5))
    let! coefficient = Gen.choose (-3, 3)
    let! shift = Gen.choose (-5, 5)
    let! seed = Gen.choose (-5, 5)
    return entries, coefficient, shift, seed
}

let private modError = "mod needs whole numbers and a positive modulus"

[<Tests>]
let tests =
    testList "Calculator list functions" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 150 }
            "map and the ordered left fold agree with an integer model through calls and pipes"
            (Prop.forAll (Arb.fromGen samples) (fun (entries, coefficient, shift, seed) ->
                let env = session []
                let input = listText entries
                let passed = $"t -> ({coefficient})*t + ({shift})"
                let step = "(a, b) -> 2*a-b"
                let mapped = entries |> List.map (fun t -> coefficient * t + shift)
                let folded = mapped |> List.fold (fun a b -> 2 * a - b) seed
                expectValue env $"map({passed}, {input})" (listText mapped)
                expectValue env $"{input} |> map({passed})" (listText mapped)
                expectValue env $"fold({step}, {seed}, {listText mapped})" (string folded)
                expectValue env $"{input} |> map({passed}) |> fold({step}, {seed})" (string folded)
                true))

        testCase "callback counts are checked even for empty lists and before reading list or seed" <| fun _ ->
            let env = session []
            let badMap = errorFrom env "map(gcd, [])"
            Expect.stringContains badMap "map" "map names the operation"
            Expect.isTrue (badMap.Contains "1" || badMap.Contains "one") "map names the unary count"
            Expect.equal (errorFrom env "map(gcd, (1 mod 0))") badMap "callback count wins over the list error"

            let badFold = errorFrom env "fold(a -> b -> a-b, 0, [])"
            Expect.stringContains badFold "fold" "fold names the operation"
            Expect.isTrue (badFold.Contains "2" || badFold.Contains "two") "fold names the binary count"
            Expect.equal (errorFrom env "fold(a -> b -> a-b, (1 mod 0), [])") badFold
                "callback count wins over the seed error"
            Expect.stringContains (errorFrom env "fold((a, b) -> a-b, (1 mod 0), [])") modError
                "a valid fold reads its seed even without entries"
            expectValue env "map(gcd(12), [8; 9])" "[4; 3]"
            expectValue env "fold(gcd, 12, [8; 6])" "2"

        testCase "grouped binders preserve free names and saved partials keep their function" <| fun _ ->
            let env = session [
                "make(z) = (x, y) -> z+x-y"
                "opair <- make(x)"
                "step(k, a, b) = a + k*b"
                "twice <- step(2)"
                "halfCall <- 10 |> ((a, b) -> a-b)"
            ]
            Expect.equal (run env "opair(5, 2)") (run env "x+3") "the free x survives substitution"
            expectValue env "twice(1, 3)" "7"
            expectValue env "3 |> (1 |> twice)" "7"
            expectValue env "fold(twice, 0, [1; 2])" "6"
            expectValue env "halfCall(3)" "7"
            let bounds = session [ "hi <- 3"; "hi(z) = total*z"; "fromOne <- sum(1)" ]
            expectValue bounds "total <- fromOne(hi, k -> k)" "6"

        testCase "map preserves entry metadata, lazy inputs and callable or live results" <| fun _ ->
            let env = session [ "offset <- 1"; "mapped <- map(t -> t+offset, [2])" ]
            expectValue env """map(t -> 4, [1 mod 0, "first"; "pause"; 2])""" """[4, "first"; "pause"; 4]"""
            let error = errorFrom env """map(t -> t, [7; "pause"; 1 mod 0])"""
            Expect.stringContains error "entry 3" "comments count toward the failing position"
            Expect.stringContains error modError "the entry's original error remains visible"
            let steps = session [ "steps <- map(c -> t -> t+c, [1; 2])" ]
            expectValue steps "trace (10) steps" "13"
            expectValue env "mapped" "[3]"
            printed env "offset <- 5" |> ignore
            expectValue env "mapped" "[7]"

        testCase "callback dependencies are checked and unit results name their position" <| fun _ ->
            let env = session [ "offset(t) = t+y" ]
            Expect.stringContains (errorFrom env "y <- map(offset, [])") "y would be circular"
                "the callback contributes dependencies before traversal"
            let error = errorFrom env "map(t -> t*(1 kg), [2])"
            Expect.stringContains error "map" "the result error names the operation"
            Expect.stringContains error "entry 1" "the result error names the position"
            Expect.isTrue (error.Contains "unit" || error.Contains "non-scalar") "a quantity cannot be carried as a result"

        testCase "an evaluated symbol does not become a named function" <| fun _ ->
            let env = session [ "inc(t) = t+1" ]
            let error = errorFrom env "fold((a, b) -> a(b), inc, [2])"
            Expect.stringContains error "inc is not a function" "the seed is the symbol inc"
            expectValue env "fold((a, b) -> a(b), t -> t+1, [2])" "3"
    ]
