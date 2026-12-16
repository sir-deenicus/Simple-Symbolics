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

let private parseErrorFrom env source =
    match parseStatement env source with
    | Error error -> error.Message.Replace("\r\n", " ").Replace("\n", " ")
    | Ok parsed -> failtestf "%s parsed as %A, expected a parse error" source parsed

let private placeholderSamples = gen {
    let! mask = Gen.choose (1, 7)
    let! a = Gen.choose (-9, 9)
    let! b = Gen.choose (-9, 9)
    let! c = Gen.choose (-9, 9)
    return (mask &&& 1 <> 0), (mask &&& 2 <> 0), (mask &&& 4 <> 0), a, b, c
}

[<Tests>]
let placeholderTests =
    testList "Call placeholders" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "placeholder positions bind open arguments left to right while preserving given arguments"
            (Prop.forAll (Arb.fromGen placeholderSamples) (fun (p1, p2, p3, a, b, c) ->
                let env = session [ "f(x, y, z) = x + 10*y + 100*z" ]
                let slots = [ p1, a; p2, b; p3, c ]
                let callArgs = slots |> List.map (fun (isOpen, v) -> if isOpen then "_" else string v) |> String.concat ", "
                let openArgs = slots |> List.choose (fun (isOpen, v) -> if isOpen then Some (string v) else None) |> String.concat ", "
                printed env $"g <- f({callArgs})" |> ignore
                expectValue env $"g({openArgs})" (string (a + 10 * b + 100 * c))
                true))

        testCase "missing trailing arguments stay a partial after applying a placeholder function" <| fun _ ->
            let env = session [ "f(x, y, z) = x + 10*y + 100*z"; "g <- f(_, 2)" ]
            expectValue env "g(1)" "a function of one argument; pipe a value into it with |>"
            expectValue env "3 |> g(1)" "321"

        testCase "forming a placeholder call avoids capturing a free variable" <| fun _ ->
            let env = session [ "f(x, y) = x + y"; "h <- f(y, _)" ]
            Expect.equal (run env "h(3)") (run env "y + 3") "h(3) keeps free y instead of capturing it"

        testCase "nested placeholders belong to the inner call and simplify supports a placeholder first argument" <| fun _ ->
            let env = session []
            expectValue env "[1.234; 5.678] |> map(round(_, 2))" "[1.23; 5.68]"
            Expect.equal (run env "x^2 - 1 |> simplify(_, full)") (run env "simplify(x^2 - 1, full)")
                "simplify(_, full) rewrites to a unary function of the expression"

        testCase "misplaced placeholders, log_2(_), and simplify mode placeholders fail at parse time" <| fun _ ->
            let env = session [ "log_2(a, b) = a + b" ]
            let expected =
                "_ can only be a whole argument of a call, such as round(_, 2); write a lambda for anything else, such as e -> e + 1"
            for source in [ "_ + 1"; "f(_ + 1, 2)"; "f(_1)"; "log_2(_)" ] do
                Expect.stringContains (parseErrorFrom env source) expected source
            Expect.stringContains (parseErrorFrom env "simplify(x, _)") "Expecting: simplify mode: light, full, or fuller"
                "simplify mode rejects a placeholder with its existing diagnostic"
            expectValue env "log_2(2, 3)" "5"
            expectValue env "2 |> log_2(_, 3)" "5"
    ]
