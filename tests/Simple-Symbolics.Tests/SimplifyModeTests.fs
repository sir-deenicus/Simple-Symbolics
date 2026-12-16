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

        testCase "square-root extraction uses the parity of a wide exponent without assuming unknown symbols real" <| fun _ ->
            let x = Expression.Symbol "x"
            let half = Expression.FromIntegerFraction(1I, 2I)
            let unknownRoot = MathNet.Symbolics.Expression.Power(Product [4Q; MathNet.Symbolics.Expression.Power(x, 2147483652Q)], half)
            Expect.equal (Expression.simplify unknownRoot) (2Q * sqrt (x ** 2147483652Q)) "keep unknown-domain symbolic powers inside the radical"

            let piRoot = MathNet.Symbolics.Expression.Power(Product [4Q; MathNet.Symbolics.Expression.Power(MathNet.Symbolics.Expression.Pi, 2147483652Q)], half)
            Expect.equal (Expression.simplify piRoot) (2Q * (MathNet.Symbolics.Expression.Pi ** 1073741826Q)) "extract wide even power of a non-negative real without narrowing"

            let realBase = abs x - 1Q
            let realOddHalfRoot = MathNet.Symbolics.Expression.Power(Product [4Q; MathNet.Symbolics.Expression.Power(realBase, 2147483650Q)], half)
            Expect.equal (Expression.simplify realOddHalfRoot) (2Q * ((abs realBase) ** 1073741825Q)) "wrap odd half-exponent of a known real in abs without narrowing"

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "simplify preserves the principal square-root value at x = -2, i and 3"
            (let x = Expression.Symbol "x"
             let atoms = [ x; abs x; MathNet.Symbolics.Expression.Pi - 4Q; -4Q; -3Q; -2Q; -1Q; 1Q; 2Q; 3Q; 4Q; 6Q; 8Q; 9Q; 12Q ]
             let atomGen = FsCheck.FSharp.Gen.elements atoms
             let factorGen =
                 FsCheck.FSharp.Gen.oneof
                     [ atomGen
                       FsCheck.FSharp.Gen.map2 (fun b k -> MathNet.Symbolics.Expression.Power(b, Expression.FromInt32 k))
                           atomGen (FsCheck.FSharp.Gen.choose (2, 5)) ]
             let radicandGen =
                 FsCheck.FSharp.Gen.oneof
                     [ factorGen
                       FsCheck.FSharp.Gen.map2 (fun a b -> Product [ a; b ]) factorGen factorGen
                       FsCheck.FSharp.Gen.map3 (fun a b c -> Product [ a; b; c ]) factorGen factorGen factorGen ]
             let points = [ FloatingPoint.Real -2.0; FloatingPoint.Complex(System.Numerics.Complex(0.0, 1.0)); FloatingPoint.Real 3.0 ]
             let evalComplex pt e =
                 match Evaluate.evaluate (dict [ "x", pt ]) e with
                 | FloatingPoint.Real r -> System.Numerics.Complex(r, 0.0)
                 | FloatingPoint.Complex c -> c
                 | other -> failtestf "Unexpected evaluation result for %A: %A" e other
             let close (a : System.Numerics.Complex) (b : System.Numerics.Complex) =
                 (a - b).Magnitude <= 1e-9 * System.Math.Max(1.0, System.Math.Max(a.Magnitude, b.Magnitude))
             FsCheck.FSharp.Prop.forAll (FsCheck.FSharp.Arb.fromGen radicandGen) (fun e ->
                 let orig = sqrt e
                 let simp = Expression.simplify orig
                 points |> List.forall (fun pt -> close (evalComplex pt orig) (evalComplex pt simp))))

        testCase "square roots and nested powers keep exact extracted forms for known-real bases and integer outer exponents" <| fun _ ->
            let x = Expression.Symbol "x"
            let piMinus4 = MathNet.Symbolics.Expression.Pi - 4Q
            Expect.equal (Expression.simplify (sqrt 32Q)) (4Q * sqrt 2Q) "sqrt(32) extracts full square factor in one pass"
            Expect.equal (Expression.simplify (sqrt (MathNet.Symbolics.Expression.Pi ** 2Q))) MathNet.Symbolics.Expression.Pi "sqrt(pi^2) reduces to pi"
            Expect.equal (Expression.simplify (sqrt ((abs x) ** 2Q))) (abs x) "sqrt(|x|^2) reduces to |x|"
            Expect.equal (Expression.simplify (sqrt (piMinus4 ** 2Q))) (abs piMinus4) "sqrt((pi - 4)^2) reduces to |pi - 4|"
            Expect.equal (Expression.simplify ((sqrt x) ** 2Q)) x "integer outer exponent flattens (sqrt x)^2"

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
