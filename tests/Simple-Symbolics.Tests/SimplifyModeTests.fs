module SimpleSymbolics.Tests.SimplifyModeTests

open Expecto
open FSharp.Data.Adaptive
open MathNet.Symbolics
open MathNet.Symbolics.Core
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private parsed env source =
    match parse env source with
    | Ok expression -> expression
    | Error error -> failtestf "Cannot parse %s: %s" source error

let private run env source = parsed env source |> evalLive env |> AVal.force

let private expandedSquare coefficient =
    let x = Expression.Symbol "x"
    let a = Expression.FromInt32 coefficient
    PureExpression(x ** 2Q + 2Q * a * x + a ** 2Q)

[<Tests>]
let tests =
    testList "Simplify modes" [
        testCase "light mode retains a typed power below the Int32 exponent range" <| fun _ ->
            let exponent = Expression.FromInteger(-2147483649I)
            let expected = PureExpression(MathNet.Symbolics.Expression.Power(2Q, exponent))
            Expect.equal (run (Env.Create()) "simplify(2^(-2147483649), light)") expected
                "a wide exponent reaches the local simplifier as a compact power"

        testCase "local exact powers respect the signed magnitude limit" <| fun _ ->
            let magnitude = 1I <<< 100000
            let boundary =
                [ -100000Q, Expression.FromIntegerFraction(1I, magnitude)
                  100000Q, Expression.FromInteger magnitude ]
            for simplify in [Expression.simplifyLite; Expression.simplify] do
                for exponent, expected in boundary do
                    let raw = MathNet.Symbolics.Expression.Power(2Q, exponent)
                    Expect.isTrue (simplify raw = expected) (sprintf "evaluate exponent %A at the limit" exponent)
                for exponent in [-2147483649Q; -100001Q; 100001Q] do
                    let raw = MathNet.Symbolics.Expression.Power(2Q, exponent)
                    Expect.equal (simplify raw) raw "keep a compact power outside the limit"

        testCase "zero and unit bases have exact local results" <| fun _ ->
            let negativeHalf = Expression.FromIntegerFraction(-1I, 2I)
            let zeroFraction = MathNet.Symbolics.Expression.Power(0Q, negativeHalf)
            Expect.equal (Expression.simplify zeroFraction) ComplexInfinity "default handles a negative numeric exponent of zero"
            Expect.equal (Expression.simplifyLite zeroFraction) zeroFraction "light leaves the fractional power intact"
            for simplify in [Expression.simplifyLite; Expression.simplify] do
                for baseExpr, exponent, expected in [
                    0Q, 0Q, 1Q
                    0Q, 5Q, 0Q
                    0Q, -5Q, ComplexInfinity
                    1Q, -2147483649Q, 1Q
                    -1Q, -2147483650Q, 1Q
                    -1Q, -2147483649Q, -1Q
                ] do
                    let raw = MathNet.Symbolics.Expression.Power(baseExpr, exponent)
                    Expect.equal (simplify raw) expected "special bases have exact results without narrowing"

        testCase "square-root extraction uses the parity of a wide symbolic exponent" <| fun _ ->
            let x = Expression.Symbol "x"
            let square = MathNet.Symbolics.Expression.Power(x, 2147483652Q)
            let root = MathNet.Symbolics.Expression.Power(Product [4Q; square], Expression.FromIntegerFraction(1I, 2I))
            let expected = 2Q * (x ** 1073741826Q)
            Expect.equal (Expression.simplify root) expected "extract the even power without narrowing its exponent"

        testCase "mode keywords ignore bindings while the data expression remains live" <| fun _ ->
            let env = Env.Create()
            run env "full <- 7" |> ignore
            run env "a <- 1" |> ignore
            let live = parsed env "simplify((x+a)^2, full)" |> evalLive env
            Expect.equal (AVal.force live) (expandedSquare 1) "full is a keyword despite its binding"
            run env "a <- 3" |> ignore
            Expect.equal (AVal.force live) (expandedSquare 3) "the retained result follows its data binding"

            run env "f(full) = simplify((x+full)^2, full)" |> ignore
            Expect.equal (run env "f(2)") (expandedSquare 2) "substitution changes the data but keeps the mode"

            let unitEnv = Env.Create()
            run unitEnv "defunit:full" |> ignore
            Expect.equal (run unitEnv "simplify((x+1)^2, full)") (expandedSquare 1)
                "a declared unit cannot consume the mode keyword"

        testCase "invalid calls report supported modes and arity" <| fun _ ->
            for source, expected in ["simplify(x, xtra)", "light, full, or fuller"; "simplify(x, full, fuller)", "simplify expects 1 or 2 arguments"] do
                match parse (Env.Create()) source with
                | Error error -> Expect.stringContains error expected "the invalid call reports its supported syntax"
                | Ok expression -> failtestf "Expected an invalid simplify call to fail: %s parsed as %A" source expression
    ]
