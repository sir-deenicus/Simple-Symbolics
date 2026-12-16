module SimpleSymbolics.Tests.FunctionValueTests

open System
open System.Threading
open Expecto
open MathNet.Symbolics
open MathNet.Symbolics.Utils
open SimpleSymbolics.MathLang.Eval
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

let private run env source =
    match parseStatement env source with
    | Ok statement -> eval env statement
    | Error error -> failtestf "%s did not parse: %s" source error.Message

let private session setup =
    let now = DateTimeOffset(2026, 12, 15, 12, 0, 0, TimeSpan.Zero)
    let env = Env.Create((fun () -> now), TimeZoneInfo.Utc, Timeout.InfiniteTimeSpan)
    for source in setup do
        match run env source with
        | EvaluationError message -> failtestf "%s failed: %s" source message
        | _ -> ()
    env

let private expectScalar env source expected =
    Expect.equal (run env source) (PureExpression expected) source

[<Tests>]
let tests =
    testList "Function values" [
        testCase "a derivative of a named or assigned lambda stays callable" <| fun _ ->
            let env = session [
                "f(t) = t^2 + 1"
                "slope <- D(t, f)"
                "formula <- t -> t^2 + 1"
                "lambdaSlope <- D(t, formula)"
            ]
            expectScalar env "slope(3)" 6Q
            expectScalar env "lambdaSlope(3)" 6Q

        testCase "simplifying a constant function keeps its argument lazy" <| fun _ ->
            let env = session [ "keep <- simplify(t -> 1)" ]
            expectScalar env "(1 mod 0) |> keep" 1Q

        testCase "a helper's free name is distinct from the source parameter" <| fun _ ->
            let env = session [
                "helper(z) = t*z"
                "f(t) = helper(t)"
                "slope <- D(t, f)"
            ]
            expectScalar env "slope(3)" (Expression.Symbol "t")

        testCase "a renamed lambda still uses its written differentiation variable" <| fun _ ->
            let env = session [
                "make(a) = x -> a+2*x"
                "slope <- D(x, make(x))"
            ]
            expectScalar env "slope(3)" 2Q

        testCase "D selects either the source parameter or a free name" <| fun _ ->
            let env = session [
                "f(t) = x*t"
                "byInput <- D(t, f)"
                "byFreeName <- D(x, f)"
            ]
            expectScalar env "byInput(3)" (Expression.Symbol "x")
            expectScalar env "byFreeName(3)" 3Q

        testCase "compose applies the second function first" <| fun _ ->
            let env = session [
                "outer(t) = t^2"
                "inner(t) = t+1"
                "both <- compose(outer, inner)"
                "withOuter <- compose(outer)"
                "piped <- inner |> withOuter"
            ]
            expectScalar env "both(3)" 16Q
            expectScalar env "piped(3)" 16Q

        testCase "a function used as a bare algebra operand contributes its dependencies" <| fun _ ->
            let env = session [ "f(t) = x+t" ]
            Expect.equal (run env "x <- D(t, f)") (EvaluationError "x would be circular: x -> x")
                "the function body reads x before the binding is installed"

        testCase "the question mark evaluates a held derivative inside a callable formula" <| fun _ ->
            let env = session [
                "f(t) = D(x, t*x)"
                "held <- simplify(f)"
                "ready <- held?"
            ]
            let x = Expression.Symbol "x"
            expectScalar env "held(3)" (diff x (3Q*x))
            expectScalar env "ready(3)" 3Q

        testCase "a formula substitutes quantity arguments through Units.replace" <| fun _ ->
            let env = session [
                "path(t) = t^2"
                "slope <- D(t, path)"
            ]
            match run env "slope(3 m/m)" with
            | UnitExpression value -> Expect.equal (value.Unit, value.Quantity) (1Q, 6Q) "dimensionless ratio"
            | result -> failtestf "expected a quantity of 6 with unit 1, got %s" (result.PrettyPrint())
            match run env "slope(3 m)" with
            | UnitExpression value -> Expect.equal (value.Unit, value.Quantity) (Units.meter.Unit, 6Q) "unit-bearing argument"
            | result -> failtestf "expected 6 m, got %s" (result.PrettyPrint())

        testCase "a constant formula stays lazy in unit expressions" <| fun _ ->
            let env = session [ "keep <- simplify(t -> 1)" ]
            match run env "keep(1 mod 0) * (2 kg)" with
            | UnitExpression value ->
                Expect.equal (value.Unit, value.Quantity) (Units.kg.Unit, 2000Q) "constant formula skips argument and preserves 2 kg"
            | result -> failtestf "expected 2 kg, got %s" (result.PrettyPrint())

        testCase "a dimensionless-only formula rejects unit-bearing arguments and accepts dimensionless ratios" <| fun _ ->
            let env = session [ "g <- simplify(t -> exp(t))" ]
            match run env "g(3 m)" with
            | EvaluationError _ -> ()
            | result -> failtestf "expected evaluation error for exp(3 m), got %s" (result.PrettyPrint())
            match run env "g(0 m/m)" with
            | UnitExpression value -> Expect.equal (value.Unit, value.Quantity) (1Q, 1Q) "exp(0 m/m) = 1"
            | result -> failtestf "expected dimensionless 1, got %s" (result.PrettyPrint())
    ]
