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

        testCase "shared propositions distinguish nonnegative and strictly positive bounds" <| fun _ ->
            let x, y = Expression.Symbol "x", Expression.Symbol "y"
            let opaque = Utils.Fn.fn "commutes" (Utils.tuple [ x; y ])
            let root = sqrt (x ** 2Q)
            let inequality = Equations.lt (x * y) 8Q
            let solve assumptions = Solving.reArrangeInEqualityWithAssumptions assumptions y inequality

            for assumptions in
                [ [ Utils.(>.) x 0Q; opaque; Utils.(<=.) x 4Q ]
                  [ Utils.(>=.) 4Q x; opaque; Utils.(<.) 0Q x ] ] do
                Expect.equal (Expression.simplifyWithAssumptions assumptions root) x "the strict bound extracts x"
                let solved = solve assumptions
                Expect.equal (solved.Left, solved.Comparer, solved.Right)
                    (y, Equations.InEquality.Lesser, 8Q / x) "the strict bound permits division without flipping"

            let nonnegative = [ Utils.(>=.) x 0Q ]
            Expect.equal (Expression.simplifyWithAssumptions nonnegative root) x "the closed bound extracts x"
            Expect.throwsT<System.ArgumentException>
                (fun () -> solve nonnegative |> ignore) "the closed bound does not establish a nonzero divisor"

            let z = Expression.Symbol "z"
            let product = x * y
            let weaker = [ Utils.(>.) x 0Q; Utils.(>.) y 0Q; Utils.Fn.fn "isReal" product ]
            let solved = Solving.reArrangeInEqualityWithAssumptions weaker z (Equations.lt (product * z) 8Q)
            Expect.equal (solved.Comparer, solved.Right) (Equations.InEquality.Lesser, 8Q / product)
                "a realness assertion preserves a sign inferred from the factors"

        testCase "realness applies to a compound expression outside a binder" <| fun _ ->
            let x, y = Expression.Symbol "x", Expression.Symbol "y"
            let subject = x + y
            let radical = sqrt (subject ** 2Q)
            let assumptions = [ Utils.Fn.fn "isReal" subject ]
            let simplify = Expression.simplifyWithAssumptions assumptions

            Expect.equal (simplify radical) (abs subject) "realness suffices for absolute value"
            Expect.equal (simplify ((abs subject) ** 2Q)) (subject ** 2Q) "the same realness evidence reaches absolute-value squares"

            let sealedBase = Id(x, "")
            let fromSealedBase = Expression.simplifyWithAssumptions [ Utils.Fn.fn "isReal" sealedBase ]
            Expect.equal (fromSealedBase (sqrt (sealedBase ** 2Q))) (abs x)
                "realness applies before the empty seal is simplified away"

            let held = Utils.summation x 1Q y radical
            Expect.equal (simplify held) (Expression.simplify held) "the bound x shadows the x in the asserted subject"

        testCase "a closed false proposition and an empty interval both reject assumptions" <| fun _ ->
            let x, y = Expression.Symbol "x", Expression.Symbol "y"
            let root = sqrt (x ** 2Q)
            let inequality = Equations.lt (x * y) 8Q

            for assumptions in
                [ [ Utils.(>.) x 0Q; Utils.(>.) 1Q 2Q ]
                  [ Utils.(>.) x 0Q; Utils.(<=.) x 0Q ] ] do
                Expect.throwsT<System.ArgumentException>
                    (fun () -> Expression.simplifyWithAssumptions assumptions root |> ignore)
                    "simplify rejects inconsistent premises"
                Expect.throwsT<System.ArgumentException>
                    (fun () -> Solving.reArrangeInEqualityWithAssumptions assumptions y inequality |> ignore)
                    "inequality rearrangement rejects inconsistent premises"

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "isRealNumber and isCertainlyPositive match numerical evaluation across small expressions"
            (let x = Expression.Symbol "x"
             let atoms =
                 [ x; abs x; MathNet.Symbolics.Expression.Pi; MathNet.Symbolics.Expression.E
                   MathNet.Symbolics.Expression.I; MathNet.Symbolics.Expression.Pi - 4Q
                   -3Q; -2Q; -1Q; 0Q; 1Q; 2Q; 3Q
                   Expression.Approximation(Approximation.Real -2.5)
                   Expression.Approximation(Approximation.Real 2.5) ]
             let exponents =
                 [ -3Q; -2Q; -1Q; Expression.FromIntegerFraction(-1I, 2I); 0Q
                   Expression.FromIntegerFraction(1I, 2I); 1Q; 2Q; 3Q
                   MathNet.Symbolics.Expression.Pi; x ]
             let atomGen = FsCheck.FSharp.Gen.elements atoms
             let expGen = FsCheck.FSharp.Gen.elements exponents
             let rec exprGen depth =
                 if depth <= 0 then atomGen
                 else
                     let sub = exprGen (depth - 1)
                     FsCheck.FSharp.Gen.oneof
                         [ atomGen
                           FsCheck.FSharp.Gen.map (fun a -> Expression.Function(MathNet.Symbolics.Function.Abs, a)) sub
                           FsCheck.FSharp.Gen.map (fun a -> Expression.Function(MathNet.Symbolics.Function.Exp, a)) sub
                           FsCheck.FSharp.Gen.map2 (fun a b -> Sum [ a; b ]) sub sub
                           FsCheck.FSharp.Gen.map2 (fun a b -> Product [ a; b ]) sub sub
                           FsCheck.FSharp.Gen.map2 (fun a b -> MathNet.Symbolics.Expression.Power(a, b)) sub expGen ]
             let rec hasSymbol = function
                 | Identifier _ -> true
                 | Sum ts | Product ts | FunctionN(_, ts) -> List.exists hasSymbol ts
                 | MathNet.Symbolics.Expression.Power(b, e) -> hasSymbol b || hasSymbol e
                 | Expression.Function(_, a) -> hasSymbol a
                 | _ -> false
             let points =
                 [ FloatingPoint.Real -2.0
                   FloatingPoint.Complex(System.Numerics.Complex(0.0, 1.0))
                   FloatingPoint.Real 3.0 ]
             let evalOrUndef env expr =
                 try Evaluate.evaluate env expr
                 with ex when ex.Message = "not supported" -> FloatingPoint.Undef
             FsCheck.FSharp.Prop.forAll (FsCheck.FSharp.Arb.fromGen (exprGen 2)) (fun e ->
                 let realOk =
                     if not (NumberProperties.Expression.isRealNumber e) then true
                     elif hasSymbol e then false
                     else
                         match evalOrUndef Map.empty e with
                         | FloatingPoint.Complex c -> abs c.Imaginary <= 1e-9 * System.Math.Max(1.0, c.Magnitude)
                         | _ -> true
                 let posOk =
                     match NumberProperties.Expression.isCertainlyPositive e with
                     | Some true ->
                         points |> List.forall (fun pt ->
                             match evalOrUndef (dict [ "x", pt ]) e with
                             | FloatingPoint.Real r -> r >= -1e-9
                             | FloatingPoint.Complex c ->
                                 abs c.Imaginary <= 1e-9 * System.Math.Max(1.0, c.Magnitude) && c.Real >= -1e-9
                             | FloatingPoint.PosInf | FloatingPoint.Undef -> true
                             | _ -> false)
                     | _ -> true
                 realOk && posOk))

        testCase "isRealNumber, tryNumber, isCertainlyPositive and sign-normalized factoring respect boundaries" <| fun _ ->
            let x = Expression.Symbol "x"
            let a = Expression.Symbol "a"
            let b = Expression.Symbol "b"
            let c = Expression.Symbol "c"
            let pi = MathNet.Symbolics.Expression.Pi
            let half = Expression.FromIntegerFraction(1I, 2I)
            let minusOneSqrt = MathNet.Symbolics.Expression.Power(-1Q, half)
            let iPi = Product [ MathNet.Symbolics.Expression.I; pi ]

            Expect.isTrue (NumberProperties.Expression.isRealNumber (1Q / pi)) "1/pi is a closed real number"
            Expect.isTrue (NumberProperties.Expression.isRealNumber (MathNet.Symbolics.Expression.Power(2Q, pi))) "2^pi is a closed real number"
            Expect.isTrue (NumberProperties.Expression.isRealNumber (pi - 4Q)) "pi - 4 is a closed real number"
            Expect.isFalse (NumberProperties.Expression.isRealNumber (Expression.Approximation(Approximation.Real System.Double.NaN))) "NaN is not a real number"
            Expect.isFalse (NumberProperties.Expression.isRealNumber (Expression.Approximation(Approximation.Real System.Double.PositiveInfinity))) "+Inf is not a real number"

            Expect.equal (NumberProperties.tryNumber minusOneSqrt) None "tryNumber returns None on (-1)^(1/2) without throwing"
            Expect.equal (NumberProperties.tryNumber iPi) None "tryNumber returns None on I * pi without throwing"
            match NumberProperties.tryNumber (Expression.Function(MathNet.Symbolics.Function.Exp, 1000Q)) with
            | None -> ()
            | Some f -> Expect.isTrue (System.Double.IsPositiveInfinity f) "exp(1000) either overflows to None or +Inf without throwing"
            match NumberProperties.tryNumber (Expression.Function(MathNet.Symbolics.Function.Abs, MathNet.Symbolics.Expression.Power(0Q, -1Q))) with
            | None -> ()
            | Some f -> Expect.isTrue (System.Double.IsPositiveInfinity f) "raw abs(1/0) either evaluates to None or +Inf without throwing"

            Expect.equal (NumberProperties.Expression.isCertainlyPositive (MathNet.Symbolics.Expression.Power(pi - 4Q, 2147483648Q))) (Some true) "wide even exponent of a real classifies without Int32 overflow"
            Expect.equal (NumberProperties.Expression.isCertainlyPositive (MathNet.Symbolics.Expression.Power(x, 2147483648Q))) None "wide even exponent of an unconstrained symbol stays unknown"
            Expect.equal (NumberProperties.Expression.isCertainlyPositive (Sum [])) None "empty sum is unknown"
            Expect.equal (NumberProperties.Expression.isCertainlyPositive (Sum [ x; 1Q ])) None "sum with an unconstrained symbol is unknown, not false"
            let tinyNegative = Expression.FromIntegerFraction(-1I, System.Numerics.BigInteger.Pow(10I, 400))
            Expect.equal (NumberProperties.Expression.isPositiveNumber tinyNegative) (Some false) "tiny negative rational does not underflow to non-negative"

            Expect.equal (Algebraic.consolidateSums (x * a + x * b + c)) (x * (a + b) + c) "consolidateSums factors symbolic divisor x without abs wrapping"
            Expect.equal (Algebraic.consolidateSums (-x * a + x * b + c)) (x * (b - a) + c) "consolidateSums normalizes leading -1 on symbolic divisor -x"
            Expect.equal (Exponents.gatherProductPowers (a ** x * b ** (-x))) (Product [ (a / b) ** x ]) "gatherProductPowers groups x and -x under normalized key x"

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
