module SimpleSymbolics.Tests.TraceTests

open System
open System.Text.RegularExpressions
open System.Threading
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open SimpleSymbolics.MathLang.Eval
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

let private fixedNow = DateTimeOffset(2026, 12, 14, 12, 0, 0, TimeSpan.Zero)
let private sessionWithLimit limit = Env.Create((fun () -> fixedNow), TimeZoneInfo.Utc, limit)
let private fresh () = sessionWithLimit Timeout.InfiniteTimeSpan

/// One statement through the REPL's path. A syntax error becomes an error result with no block.
let private run env source : LineOutcome =
    match parseStatement env source with
    | Ok expr -> evalLine env expr |> AVal.force
    | Error error -> { Trace = None; Result = EvaluationError error.Message; TimeLimitNotes = [] }

let private printed (line: LineOutcome) = line.Result.PrettyPrint()

/// A line's printed result or its error message, comparable without structural equality.
let private outcome (line: LineOutcome) =
    match line.Result with
    | EvaluationError message -> Error message
    | result -> Ok(result.PrettyPrint())

let private session setup =
    let env = fresh ()
    for source in setup do
        match (run env source).Result with
        | EvaluationError message -> failtestf "setup line %s failed: %s" source message
        | _ -> ()
    env

/// The printed value of the design's expected text, computed in a fresh session, so results are
/// compared as values and not as the design's spelling of them.
let private valueOf text =
    match run (fresh ()) text with
    | { Result = EvaluationError message } -> failtestf "expected text %s does not evaluate: %s" text message
    | line -> printed line

let private expectValue env source expected =
    match run env source with
    | { Result = EvaluationError message } -> failtestf "%s failed: %s" source message
    | line -> Expect.equal (printed line) (valueOf expected) source

/// A syntax error contains the message after FParsec's position; an evaluation error is the message.
let private expectError env source message =
    match parseStatement env source with
    | Error error -> Expect.stringContains error.Message message source
    | Ok _ ->
        match (run env source).Result with
        | EvaluationError actual -> Expect.equal actual message source
        | result -> failtestf "Expected %s to fail with %s, got %s" source message (result.PrettyPrint())

/// Block lines with each `{text}` replaced by the printed value of text.
let private blockOf (template: string list) =
    template |> List.map (fun line -> Regex.Replace(line, @"\{([^}]*)\}", fun m -> valueOf m.Groups.[1].Value))

let private expectTrace env source template expected =
    let line = run env source
    Expect.equal line.Block (blockOf template) (source + " block")
    match line.Result with
    | EvaluationError message -> failtestf "%s failed: %s" source message
    | _ -> Expect.equal (printed line) (valueOf expected) (source + " result")

let private modFailure = "mod needs whole numbers and a positive modulus"
let private assigned = "x is assigned; write open x to use x as a variable again"

/// Generated pipeline steps: each step's written text and the call it stands for.
let private stepCalls =
    Map [ "expand", sprintf "expand(%s)"
          "simplify", sprintf "simplify(%s)"
          "D(x)", sprintf "D(x, %s)"
          "eval", sprintf "eval(%s)"
          "+3", sprintf "(%s) + 3"
          "-2", sprintf "(%s) - 2"
          "*2", sprintf "(%s)*2"
          "^2", sprintf "(%s)^2"
          "(e -> e*e + 1)", (fun e -> sprintf "(%s)*(%s) + 1" e e)
          "keep", sprintf "keep(%s)"
          "g", sprintf "g(%s)"
          "(e -> e mod 0)", sprintf "(%s) mod 0" ]

let private chains = gen {
    let! a = Gen.elements [ "x"; "2"; "3" ]
    let! b = Gen.elements [ "x"; "2"; "3" ]
    let! start = Gen.elements [ a; sprintf "%s + %s" a b; sprintf "%s*%s" a b; sprintf "%s^2" a ]
    let! count = Gen.choose (1, 3)
    let! steps = Gen.listOfLength count (Gen.elements (Map.keys stepCalls |> List.ofSeq))
    return start, steps }

let private pipeline start steps = String.concat " |> " (start :: steps)
let private listForm start steps = sprintf "trace %s [%s]" start (String.concat "; " steps)
let private chainConfig = { FsCheckConfig.defaultConfig with maxTest = 150 }

/// The generated steps' functions. g is also the unit gram, so a list entry g must read as a name.
let private stepSession () = session [ "keep(t) = 1"; "g(t) = t + 1" ]

[<Tests>]
let tests =
    testList "Calculator trace" [
        testCase "a trace applies each step to both sides in order with each label before its result" <| fun _ ->
            expectTrace (fresh ()) """trace 2*x + 3 = 7 [-3, "subtract 3"; /2, "divide by 2"]"""
                [ "{2*x + 3 = 7}"; "1: subtract 3:"; "⟹ {2*x = 4}"; "2: divide by 2:"; "⟹ {x = 2}" ] "x = 2"

        testCase "hold receives its operand as written and a leading comment keeps the start" <| fun _ ->
            expectTrace (fresh ()) """trace hold(13*11*7*5*3) ["multiply out the product"; simplify]"""
                [ "{hold(13*11*7*5*3)}"; "1: multiply out the product"; "2: ⟹ {15015}" ] "15015"

        testCase "a complete call stays complete and a stored partial call applies" <| fun _ ->
            let env = session [ "full <- y + 1"; "f <- applyToLeft(expand)" ]
            expectValue env "simplify(full)" "1 + y"
            expectValue env "(x + 1)^2 = 4 |> f" "1 + 2*x + x^2 = 4"

        testCase "substitution keeps a lambda's parameter and a complete call returning a function applies" <| fun _ ->
            let env = session [ "k(n) = x -> x + n" ]
            expectValue env "3 |> k(x)" "3 + x"
            expectValue env "3 |> k(2)" "5"
            expectError env "k(2, 3)" "Arity mismatch: k expects 1 args, got 2"

        testCase "call targets substitute and the cycle check walks function bodies and variables" <| fun _ ->
            let env = session [ "use(f, t) = f(t)"; "g(t) = t + 1"; "combine(t) = y + t" ]
            expectValue env "use(z -> z + 1, 2)" "3"
            expectError env "f <- x -> f(x)" "f would be circular: f -> f"
            expectValue env "g <- g(2)" "3"
            expectError env "y <- use(combine, 1)" "y would be circular: y -> y"
            let both = session [ "f(t) = t + x"; "a <- 1"; "f <- a" ]
            expectError both "a <- f + 1" "a would be circular: a -> f -> a"
            expectValue both "x <- f + 1" "2"

        testCase "a trace outside a trace line prints no block and evaluates under units" <| fun _ ->
            let env = session [ "h(t) = trace t []" ]
            for source, expected in [ "h(2) * (1 kg)", "2 kg"
                                      """expand(trace (x + 1)^2 ["square of a sum"])""", "1 + 2*x + x^2" ] do
                expectValue env source expected
                Expect.isEmpty (run env source).Block source

        testCase "a written nested trace is refused but a trace read through a variable is a value" <| fun _ ->
            let env = session [ "y <- trace x []" ]
            expectError env "trace (trace x [factor] |> expand)" "a trace cannot contain another trace"
            expectTrace env "trace y [+1]" [ "{x}"; "1: ⟹ {1 + x}" ] "1 + x"

        testCase "a trace with a unit result shows no scalar steps and keeps the plain result" <| fun _ ->
            let env = fresh ()
            expectTrace env """trace 2 [+1, "add one"; e -> e * (1 kg)]"""
                [ "2"; "steps with units or dates are not shown" ] "3 kg"
            expectValue env "2 |> +1 |> (e -> e * (1 kg))" "3 kg"

        // Defect: the unit evaluator's failure prints the cleared or partial scalar record, such as
        // `1: +1` or `1: ⟹ 3`, beside the unit evaluator's error.
        testCase "a trace failing in the unit evaluator shows no steps and fails as its plain chain" <| fun _ ->
            let env = fresh ()
            let line = run env "trace 2 [+1; e -> (e * 1 kg) + (1 m)]"
            Expect.equal line.Block [ "2"; "steps with units or dates are not shown" ] "block"
            match line.Trace with
            | Some { Observation = TraceObservation.UnitOrDatePass; FailedAt = Some 2 } -> ()
            | _ -> failtest "Expected a unit pass that failed at step 2"
            match outcome (run env "2 |> +1 |> (e -> (e * 1 kg) + (1 m))") with
            | Error message -> Expect.equal (outcome line) (Error("trace step 2: " + message)) "the second item fails"
            | Ok result -> failtestf "the plain chain gave %s" result

        testCase "a failing start prints the start as written and names the start" <| fun _ ->
            let line = run (fresh ()) "trace (1 mod 0) [+1]"
            Expect.equal line.Block [ "1 mod 0" ] "block"
            Expect.equal (outcome line) (Error("trace start: " + modFailure)) "the start fails"
            match line.Trace with
            | Some { Observation = TraceObservation.ScalarSteps values; FailedAt = Some 0 } ->
                Expect.isTrue (Map.isEmpty values) "no computed items before the start"
            | _ -> failtest "Expected a scalar pass that failed at the start"

        // Defect: the final step's completed body, or a later read of the assigned trace, is computed
        // as a value and not as a statement, so a body that solves fails with `invalid unit expression`.
        testCase "a final step whose body solves gives the plain pipeline's solution" <| fun _ ->
            let env = session [ "findroot(t) = solve for x in x = t" ]
            let block = [ "2"; "1: ⟹ {solve for x in x = 2}" ]
            expectValue env "2 |> findroot" "solve for x in x = 2"
            expectTrace env "trace (2 |> findroot)" block "solve for x in x = 2"
            expectTrace env "answer <- trace (2 |> findroot)" block "solve for x in x = 2"
            expectTrace env "answer" [] "solve for x in x = 2"

        testCase "a timed-out expand falls back inside its step and the step still adds one" <| fun _ ->
            let line = run (sessionWithLimit TimeSpan.Zero) "trace (x + 1)^2 [e -> expand(e) + 1]"
            Expect.equal (printed line) (valueOf "(x + 1)^2 + 1") "the unexpanded square plus one"
            Expect.hasLength line.Notes 1 "one note"

        testCase "the statement reader joins lines while a list is open, outside quoted text" <| fun _ ->
            let readAll lines =
                lines
                |> List.mapi (fun i line -> i + 1, line)
                |> List.fold (fun (pending, complete) (number, line) ->
                    match readStatement pending number line with
                    | Complete statement -> None, complete @ [ statement ]
                    | Pending statement -> Some statement, complete) (None, [])
            let labelled = [ "f(trace x ["; "+1, \"a ] in a label\";"; "*2])" ]
            let pending, complete = readAll (labelled @ [ "y" ])
            Expect.isNone pending "nothing left open"
            Expect.equal (complete |> List.map (fun s -> s.FirstLine, s.Lines)) [ 1, labelled; 4, [ "y" ] ] "two statements"
            match readAll [ "trace x [+1;" ] with
            | Some open', [] -> Expect.equal (unclosedList open') (1, "the list is not closed") "unclosed at line 1"
            | other -> failtestf "Expected one pending statement, got %A" other
            match readAll [ "trace x [+1, \"open"; "*2]" ] with
            | None, [ statement ] ->
                match parseStatement (fresh ()) statement.Joined with
                | Error error -> Expect.equal error.Line 1L "the unclosed quote's physical line"
                | Ok expr -> failtestf "Expected a syntax error, got %A" expr
            | other -> failtestf "Expected one statement, got %A" other
            match readAll [ "trace 2 [e -> e +"; "1]" ] with
            | None, [ statement ] -> expectValue (fresh ()) statement.Joined "3"
            | other -> failtestf "Expected one statement, got %A" other

        testCase "a piped value fills the last parameter and a bare name is a partial" <| fun _ ->
            let env = session [ "div(a, b) = a / b" ]
            expectValue env "2 |> div(10)" "5"
            expectValue env "2 |> (10 |> div)" "5"

        testCase "D takes the differentiation variable first" <| fun _ ->
            let env = fresh ()
            expectValue env "D(y, x*y)?" "x"
            expectError env "D(x*y, y)" "D expects the differentiation variable first: D(x, expression)"

        // Defect: the library printer writes the variable last or folds a repeated derivative into an
        // order argument, such as D(x,x*y,2), so a printed result fails to parse or names the wrong variable.
        testCase "a printed held derivative parses back to the same derivative" <| fun _ ->
            let parse source =
                match parseStatement (fresh ()) source with
                | Ok expr -> expr
                | Error error -> failtestf "%s does not parse: %s" source error.Message
            for source in [ "D(x, x*y)"; "D(y, x*y)"; "D(x, D(x, x*y))" ] do
                let shown = printed (run (fresh ()) source)
                Expect.equal (parse shown) (parse source) shown

        testCase "a trace never computes an input its step ignores" <| fun _ ->
            let env = session [ "keep(t) = 1" ]
            expectTrace env "trace ((1 mod 0) |> keep)" [ "1 mod 0"; "1: ⟹ 1" ] "1"
            expectValue env "(1 mod 0) |> keep" "1"

        // Model: result i is computed exactly when no later step ignores its input, so after the last
        // keep at position m, results m..n print values and earlier items print as written. The
        // first failing step at or after m ends the line; the plain prefixes give every value.
        testPropertyWithConfig chainConfig "a trace gives its plain chain's answer and prints only computed results"
            (Prop.forAll (Arb.fromGen chains) (fun (start, steps) ->
                let env = stepSession ()
                let last = steps |> List.tryFindIndexBack ((=) "keep") |> Option.map ((+) 1) |> Option.defaultValue 0
                let failing =
                    steps |> List.indexed
                    |> List.tryFind (fun (i, step) -> i + 1 >= last && step = "(e -> e mod 0)")
                    |> Option.map (fst >> (+) 1)
                let prefix i = printed (run env (pipeline start (List.take i steps)))
                let item i =
                    if i >= last then sprintf "%d: ⟹ %s" i (prefix i) else sprintf "%d: %s" i steps.[i - 1]
                let shown = failing |> Option.map (fun j -> j - 1) |> Option.defaultValue steps.Length
                let expectedBlock = (if last = 0 then prefix 0 else start) :: List.map item [ 1 .. shown ]
                let plain = run env (pipeline start steps)
                let traced = run env (listForm start steps)
                Expect.equal traced.Block expectedBlock "block"
                match traced.Trace with
                | Some { Observation = TraceObservation.ScalarSteps values; FailedAt = failedAt } ->
                    Expect.equal (values |> Map.toList |> List.map fst) [ last .. shown ] "observed positions"
                    Expect.equal failedAt failing "failed position"
                | _ -> failtest "Expected scalar trace observations"
                match failing with
                | Some j ->
                    Expect.equal (outcome plain) (Error modFailure) "plain failure"
                    Expect.equal (outcome traced) (Error(sprintf "trace step %d: %s" j modFailure)) "trace failure"
                | None -> Expect.equal (printed traced) (printed plain) "result"))

        testCase "reevaluating a trace leaves the previous observations intact" <| fun _ ->
            let env = session [ "x <- 1" ]
            let live =
                match parseStatement env "trace x [+1]" with
                | Ok expr -> evalLine env expr
                | Error error -> failtest error.Message
            let observed line =
                match line.Trace with
                | Some { Observation = TraceObservation.ScalarSteps values } ->
                    values |> Map.map (fun _ value -> value.PrettyPrint())
                | _ -> failtest "Expected scalar trace observations"
            let before = AVal.force live
            run env "x <- 10" |> ignore
            let after = AVal.force live
            Expect.equal (observed after) (Map.ofList [ 0, "10"; 1, "11" ]) "the live trace sees the new binding"
            Expect.equal (observed before) (Map.ofList [ 0, "1"; 1, "2" ]) "the first snapshot keeps its original values"

        testPropertyWithConfig chainConfig "a pipe means its call and a pipeline trace means its list form"
            (Prop.forAll (Arb.fromGen chains) (fun (start, steps) ->
                let env = stepSession ()
                let call = steps |> List.fold (fun inner step -> stepCalls.[step] inner) start
                Expect.equal (outcome (run env (pipeline start steps))) (outcome (run env call)) call
                let byList = run env (listForm start steps)
                let byPipeline = run env (sprintf "trace (%s)" (pipeline start steps))
                Expect.equal byPipeline.Block byList.Block "block"
                Expect.equal (outcome byPipeline) (outcome byList) "result"))

        testCase "an inner pipe stays inside the start of a pipeline trace" <| fun _ ->
            let env = session [ "inc(t) = t + 1" ]
            expectTrace env "trace ((x |> inc)^2 |> expand)" [ "{(1 + x)^2}"; "1: ⟹ {1 + 2*x + x^2}" ] "1 + 2*x + x^2"

        testCase "D refuses an assigned variable in every spelling until open removes the binding" <| fun _ ->
            let env = fresh ()
            Expect.equal (printed (run env "dx <- D(x)")) "a function of one argument; pipe a value into it with |>" "dx"
            run env "x <- 3" |> ignore
            for source in [ "D(x)"; "D(x, x^2)"; "x^2 |> D(x)"; "x^2 |> dx"; "d/dx x^2"; "dy <- D(x)" ] do
                expectError env source assigned
            Expect.equal (printed (run env "open x")) "opened x" "open"
            expectValue env "x" "x"
            expectValue env "D(x, x^2)?" "2*x"
            expectValue env "x^3 |> dy |> eval" "3*x^2"
            let failing = session [ "a <- 2"; "x <- 1 mod a"; "a <- 0" ]
            expectError failing "D(x)" assigned

        testCase "the cycle check counts D's variable, also inside a stored partial" <| fun _ ->
            let env = fresh ()
            expectError env "x <- D(x, x^2)?" "x would be circular: x -> x"
            expectValue env "x" "x"
            expectValue env "slope <- D(x, x^2)?" "2*x"
            run env "dx <- D(x)" |> ignore
            expectError env "x <- 3 |> dx |> eval" "x would be circular: x -> dx -> x"

        testCase "a trace start follows the ordinary rules and a list prints as written" <| fun _ ->
            let env = fresh ()
            Expect.equal (printed (run env "steps <- [-3; +3]")) "[-3; +3]" "the list as written"
            expectTrace env "trace (10) steps" [ "10"; "1: ⟹ 7"; "2: ⟹ 10" ] "10"
            expectError env "trace 10 steps" "trace needs a list of steps after its start"
            expectValue env "trace 10 [3]" "13"
            expectValue env "trace 10 [+3]" "13"

        testCase "a refused trace assignment prints no block and keeps the old binding" <| fun _ ->
            let env = session [ "q <- 3" ]
            let line = run env "q <- trace q [+1]"
            Expect.equal (outcome line) (Error "q would be circular: q -> q") "refused"
            Expect.isEmpty line.Block "no block"
            expectValue env "q" "3"

        testCase "syntax-reading forms see trace items as written and computed items print values" <| fun _ ->
            let env = session [ "feed(t, f) = f(t)" ]
            expectTrace env "trace (2*3 |> (z -> hold(z)))" [ "2*3"; "1: ⟹ {hold(2*3)}" ] "hold(2*3)"
            expectValue env "2*3 |> (z -> hold(z))" "hold(2*3)"
            expectTrace env "trace (expand |> feed((x + 1)^2))" [ "expand"; "1: ⟹ {1 + 2*x + x^2}" ] "1 + 2*x + x^2"
            expectValue env "expand |> feed((x + 1)^2)" "1 + 2*x + x^2"
            expectTrace env "trace (gcd(6, 9) |> (z -> hold(z)))" [ "3"; "1: ⟹ {hold(3)}" ] "hold(3)"
    ]
