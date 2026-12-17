module SimpleSymbolics.Tests.CalculatorTimeLimitTests

open System
open System.Threading
open Expecto
open FSharp.Data.Adaptive
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open SimpleSymbolics.MathLang.Eval
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

let private fixedNow = DateTimeOffset(2026, 11, 30, 12, 0, 0, TimeSpan.Zero)

let private run limit source =
    let env = Env.Create((fun () -> fixedNow), TimeZoneInfo.Utc, limit)
    match parse env source with
    | Ok expr ->
        let line = evalLine env expr |> AVal.force
        line.Result, line.TimeLimitNotes
    | Error message -> failtestf "Could not parse %s: %s" source message

let private x, y = symbol "x", symbol "y"

[<Tests>]
let tests =
    testList "Calculator time limit" [
        test "a timed-out simplify returns its input with one note" {
            match run TimeSpan.Zero "simplify(x*(x+y), full)" with
            | PureExpression e, notes ->
                Expect.equal e (x * (x + y)) "input unchanged"
                Expect.equal notes [ ReachedLimit("simplify full", TimeSpan.Zero) ] "one limit note"
            | other -> failtestf "Expected an expression, got %A" other
            match run Timeout.InfiniteTimeSpan "simplify(x*(x+y), full)" with
            | PureExpression e, notes ->
                Expect.equal e (x * x + x * y) "simplified"
                Expect.isEmpty notes "no note"
            | other -> failtestf "Expected an expression, got %A" other
        }

        test "the scalar and unit passes share one bounded call" {
            let _, notes = run TimeSpan.Zero "simplify(x*(x+y), full)*(1 kg)"
            Expect.hasLength notes 1 "one note"
        }

        test "a malformed expand reports its arity error under a zero limit" {
            match run TimeSpan.Zero "expand(x, y)" with
            | EvaluationError message, _ -> Expect.stringContains message "expand expects 1 argument, got 2" "arity error"
            | other -> failtestf "Expected an arity error, got %A" other
        }
    ]
