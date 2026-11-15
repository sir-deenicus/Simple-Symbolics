module SimpleSymbolics.Tests.SolverTests

open System
open Expecto
open FsCheck.FSharp
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Core
open MathNet.Symbolics.NumberProperties
open MathNet.Symbolics.Utils
open MathNet.Symbolics.Equations
open MathNet.Symbolics.Solving

let private x, a, b = V "x", V "a", V "b"

let private solve domain target equation =
    match solveForChecked domain target equation with
    | Ok branches -> branches
    | Error reason -> failtestf "Solver rejected %A: %s" equation.Definition reason

let private exactRoots branches =
    branches
    |> List.map (function
        | { Conditions = []; Outcome = SolveOutcome.ExactRoot value } -> value
        | other -> failtestf "Expected an unconditional exact root, got %A" other)
    |> Collections.Generic.HashSet<Expression>

let private rationalRoots =
    let rational = gen {
        let! n = Gen.choose (-8, 8)
        let! d = Gen.choose (1, 5)
        return Expression.FromInt32 n / Expression.FromInt32 d
    }
    gen {
        let! degree = Gen.choose (1, 4)
        return! Gen.listOfLength degree rational
    }

// A function kernel, a nonzero factor and one or two distinct rational values for the kernel.
let private kernelProducts =
    let ratio = Gen.zip (Gen.choose (-4, 6)) (Gen.choose (1, 3))
    gen {
        let! exponential = Gen.elements [true; false]
        let! factor = Gen.zip (Gen.elements [-3; -1; 2; 5]) (Gen.choose (1, 3))
        let! count = Gen.choose (1, 2)
        let! values = Gen.listOfLength count ratio
        return exponential, factor, List.distinctBy (fun (n, d) -> float n / float d) values
    }

[<Tests>]
let tests =
    testList "Scalar solver" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "expanded polynomials recover their rational roots"
            (Prop.forAll (Arb.fromGen rationalRoots) (fun roots ->
                let polynomial = roots |> List.map (fun r -> x - r) |> product |> Algebraic.expand
                let actual = solve ScalarDomain.Real x (Equation(polynomial, 0Q)) |> exactRoots
                actual.SetEquals roots))

        testCase "a*x = b includes exactly the solutions allowed by a and b" <| fun _ ->
            let branches = solve ScalarDomain.Real x (Equation(a*x, b))
            let active av bv =
                let value e = e |> replaceSymbolWith av a |> replaceSymbolWith bv b |> Expression.simplify
                let holds = function
                    | FunctionN (Equal, [l; r]) -> value l = value r
                    | FunctionN (NotEqual, [l; r]) -> value l <> value r
                    | guard -> failtestf "Unexpected guard %A" guard
                branches |> List.filter (fun branch -> List.forall holds branch.Conditions)
                         |> List.map (fun branch ->
                             match branch.Outcome with
                             | SolveOutcome.ExactRoot root -> SolveOutcome.ExactRoot (value root)
                             | outcome -> outcome)
            Expect.equal (active 2Q 6Q) [SolveOutcome.ExactRoot 3Q] "2*x = 6"
            Expect.equal (active 0Q 0Q) [SolveOutcome.AllValues] "0*x = 0"
            Expect.isEmpty (active 0Q 1Q) "0*x = 1"

        testCase "a solved factor and an unresolved quintic both survive" <| fun _ ->
            let quintic = x**5 + x + 1Q
            let equation = Equation(x*quintic, 0Q)
            let branches = solve ScalarDomain.Complex x equation
            let known, remaining = branches |> List.partition (fun branch -> branch.Outcome = SolveOutcome.ExactRoot 0Q)
            Expect.isTrue ((exactRoots known).SetEquals [0Q]) "The zero factor contributes a root"
            match remaining with
            | [{ Conditions = []; Outcome = SolveOutcome.Unresolved (eq, _) }] ->
                Expect.equal eq.Definition (quintic, 0Q) "The quintic remains to be solved"
            | other -> failtestf "Expected the unresolved quintic, got %A" other
            Expect.throwsT<InvalidOperationException> (fun () -> solveFor x equation |> ignore)
                "The list API cannot return a partial solution"

        testCase "x squared equals a*x has both exact roots" <| fun _ ->
            let branches = solve ScalarDomain.Real x (Equation(x**2, a*x))
            Expect.isTrue ((exactRoots branches).SetEquals [0Q; a]) "The symbolic linear remainder contributes a"

        testCase "solving d/t = v retains the denominator restriction" <| fun _ ->
            let d, t, v = V "d", V "t", V "v"
            let branches = solve ScalarDomain.Real d (Equation(d/t, v))
            Expect.equal branches [{ Conditions = [t <>. 0Q]; Outcome = SolveOutcome.ExactRoot (v*t) }]
                "The distance is v*t whenever t is nonzero"

        testCase "the domain determines the preimage of exp(x) = 5" <| fun _ ->
            let equation = Equation(exp x, 5Q)
            let realRoots = solve ScalarDomain.Real x equation |> exactRoots
            Expect.isTrue (realRoots.SetEquals [ln 5Q])
                "The real logarithm is the only real solution"
            match solve ScalarDomain.Complex x equation with
            | [{ Conditions = []; Outcome = SolveOutcome.Unresolved (eq, UnresolvedReason.ComplexExponentialFamily) }] ->
                Expect.equal eq.Definition equation.Definition "The periodic family belongs to the original equation"
            | other -> failtestf "Expected the unresolved complex exponential family, got %A" other

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "a polynomial in exp(-t) or |t| has the real roots of each kernel value"
            (Prop.forAll (Arb.fromGen kernelProducts) (fun (exponential, factor, values) ->
                let t = V "t"
                let kernel = if exponential then exp (-t) else abs t
                let ratio (n, d) = Expression.FromInt32 n / Expression.FromInt32 d
                let left = ratio factor * product [ for v in values -> kernel - ratio v ] |> Algebraic.expand
                let actual =
                    solve ScalarDomain.Real t (Equation(left, 0Q))
                    |> exactRoots |> Seq.map Expression.forceToFloat |> Seq.sort |> Seq.toList
                let expected =
                    [ for n, d in values do
                        let r = float n / float d
                        if exponential then
                            if r > 0.0 then yield -(Math.Log r)
                        elif r > 0.0 then yield! [r; -r]
                        elif r = 0.0 then yield 0.0 ]
                    |> List.sort
                actual.Length = expected.Length
                && List.forall2 (fun (x: float) y -> Math.Abs (x - y) < 1e-9) actual expected))

        testCase "terms in one exponential are collected before the logarithm" <| fun _ ->
            let t, m, M = V "t", V "m", V "M"
            let equation = Equation(a * exp (-t) + m * exp (-t) + 2Q * exp (-t) - a, M)
            let coefficient = a + m + 2Q
            let value = (M + a) / coefficient
            let identity = { Conditions = [(M + a) ==. 0Q; coefficient ==. 0Q]; Outcome = SolveOutcome.AllValues }
            Expect.equal (solve ScalarDomain.Real t equation)
                [ { Conditions = [value >. 0Q; coefficient <>. 0Q]; Outcome = SolveOutcome.ExactRoot (-(ln value)) }
                  identity ]
                "The real root needs a nonzero coefficient and a positive logarithm argument"
            Expect.equal (solve ScalarDomain.Complex t equation)
                [ { Conditions = [coefficient <>. 0Q]
                    Outcome = SolveOutcome.Unresolved (Equation(exp (-t), value), UnresolvedReason.ComplexExponentialFamily) }
                  identity ]
                "The complex result stops at the collected exponential"

        testCase "a logarithm of an absolute value gives both real preimages" <| fun _ ->
            let y, y0, t = V "y", V "y0", V "t"
            let reference = abs (-x - y0)
            let equation = Equation(-(ln (abs (-x - y))) + ln reference, t)
            let distance = exp (-(t - ln reference))
            match solve ScalarDomain.Real y equation with
            | [ { Conditions = first; Outcome = SolveOutcome.ExactRoot low }
                { Conditions = second; Outcome = SolveOutcome.ExactRoot high } ] ->
                Expect.equal (first, second) ([reference >. 0Q], [reference >. 0Q])
                    "The target-free logarithm needs a positive argument"
                Expect.equal (List.map Algebraic.expand [low; high]) (List.map Algebraic.expand [-x - distance; -x + distance])
                    "The argument of the absolute value takes both signs"
            | other -> failtestf "Expected two guarded exact roots, got %A" other
            match solve ScalarDomain.Complex y equation with
            | [ { Conditions = guards; Outcome = SolveOutcome.Unresolved (eq, UnresolvedReason.ComplexPreimage Ln) } ] ->
                Expect.equal guards [reference <>. 0Q] "The complex logarithm needs a nonzero argument"
                Expect.equal eq.Left (ln (abs (-x - y))) "The residual stops at the logarithm of the target"
            | other -> failtestf "Expected the unresolved complex logarithm, got %A" other

        testCase "|t| = c has two real roots only for a nonnegative c" <| fun _ ->
            let t, c = V "t", V "c"
            Expect.equal (solve ScalarDomain.Real t (Equation(abs t, c)))
                [ { Conditions = [c >=. 0Q]; Outcome = SolveOutcome.ExactRoot c }
                  { Conditions = [c >=. 0Q]; Outcome = SolveOutcome.ExactRoot (-c) } ]
                "Both signs are roots when c is nonnegative"

        testCase "exp and abs of a complex operand are not inverted over the reals" <| fun _ ->
            let t = V "t"
            let unresolved equation =
                match solve ScalarDomain.Real t equation with
                | [ { Conditions = []; Outcome = SolveOutcome.Unresolved (eq, _) } ] -> eq.Definition
                | other -> failtestf "Expected the original equation unresolved, got %A" other
            let circle = Equation(abs (t + Constant Constant.I), 1Q)
            Expect.equal (unresolved circle) circle.Definition
                "t = 0 solves |t + i| = 1 and solves neither t + i = 1 nor t + i = -1"
            let periodic = Equation(exp (t + 2Q * Constant Constant.Pi * Constant Constant.I), 5Q)
            Expect.equal (unresolved periodic) periodic.Definition
                "t = ln 5 solves exp(t + 2*pi*i) = 5 and does not solve t + 2*pi*i = ln 5"

        testCase "numerical kernel candidates leave the equation unresolved" <| fun _ ->
            let t = V "t"
            let quartic = exp t ** 4 + exp t + 1Q
            match solve ScalarDomain.Complex t (Equation(quartic, 0Q)) with
            | [ { Conditions = []; Outcome = SolveOutcome.Unresolved (eq, _) } ] ->
                Expect.equal (Algebraic.expand (eq.Left - eq.Right)) quartic
                    "An estimate of exp(t) must not replace the quartic equation"
            | other -> failtestf "Expected the quartic equation unresolved, got %A" other

        testCase "a kernel inside a kernel is solved level by level" <| fun _ ->
            let t = V "t"
            let outer = abs ((abs t - 4Q) ** 2)
            let roots = solve ScalarDomain.Real t (Equation((outer - 1Q) * (outer - 4Q), 0Q)) |> exactRoots
            Expect.isTrue (roots.SetEquals (List.map Expression.FromInt32 [-6; -5; -3; -2; 2; 3; 5; 6]))
                "|t| is 3 or 5 when the outer value is 1, and 2 or 6 when the outer value is 4"
    ]
