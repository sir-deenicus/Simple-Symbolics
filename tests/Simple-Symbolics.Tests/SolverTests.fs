module SimpleSymbolics.Tests.SolverTests

open System
open Expecto
open FsCheck.FSharp
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Core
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
    ]
