module SimpleSymbolics.Tests.QuarticTests

open System
open Expecto
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Core
open MathNet.Symbolics.NumberProperties
open MathNet.Symbolics.Utils
open MathNet.Symbolics.Equations
open MathNet.Symbolics.Solving

let private x = V "x"

let private roots polynomial =
    solveFor x (Equation(polynomial, 0Q)) |> List.map (fun (eq: Equation) -> eq.Right)

let private floatCoefficients polynomial =
    Polynomial.coefficients x polynomial |> Array.map Expression.forceToFloat

/// f(z) for coefficients ordered from the constant term up.
let private evaluate (coeffs: float[]) (z: Numerics.Complex) =
    Array.foldBack (fun (c: float) acc -> acc * z + Numerics.Complex(c, 0.0)) coeffs Numerics.Complex.Zero

/// Disagreements between solveFor's roots and the reference model, FindRoots.Polynomial, which
/// counts a root as real when its imaginary part is below 1e-6.
let private disagreements polynomial =
    let coeffs = floatCoefficients polynomial
    let expected =
        MathNet.Numerics.FindRoots.Polynomial coeffs
        |> Array.filter (fun z -> Math.Abs z.Imaginary < 1e-6)
        |> Array.map (fun z -> z.Real)
        |> Array.sort
        |> Array.toList
    try
        let found = roots polynomial
        let real = found |> List.choose (fun r -> r.ToFloat()) |> List.distinct |> List.sort
        [ if real.Length <> expected.Length
             || List.exists2 (fun (a: float) b -> Math.Abs(a - b) > 1e-6) real expected then
              $"{Infix.format polynomial}: real roots {real}, reference {expected}"
          for r in found do
              let residual = Numerics.Complex.Abs(evaluate coeffs (r.ToComplex()))
              if not (residual <= 1e-6) then
                  $"{Infix.format polynomial}: |f({Infix.format r})| = {residual}" ]
    with ex -> [ $"{Infix.format polynomial}: {ex.Message}" ]

/// The discriminant of the monic quartic x^4 + b x^3 + c x^2 + d x + e.
let private discriminant b c d e =
    256 * pown e 3 - 192 * b * d * pown e 2 - 128 * pown c 2 * pown e 2 + 144 * c * pown d 2 * e
    - 27 * pown d 4 + 144 * pown b 2 * c * pown e 2 - 6 * pown b 2 * pown d 2 * e
    - 80 * b * pown c 2 * d * e + 18 * b * c * pown d 3 + 16 * pown c 4 * e - 4 * pown c 3 * pown d 2
    - 27 * pown b 4 * pown e 2 + 18 * pown b 3 * c * d * e - 4 * pown b 3 * pown d 3
    - 4 * pown b 2 * pown c 3 * e + pown b 2 * pown c 2 * pown d 2

let private sortedFloats expressions =
    expressions
    |> List.map (fun (r: Expression) ->
        match r.ToFloat() with
        | Some v -> v
        | None -> failtestf "Root %s is not real" (Infix.format r))
    |> List.sort

[<Tests>]
let tests =
    testList "Quartic roots" [
        testCase "every monic quartic with coefficients in [-3, 3] and simple roots matches the reference" <| fun _ ->
            let range = [ -3 .. 3 ]
            let failures =
                [ for b in range do
                    for c in range do
                        for d in range do
                            for e in range do
                                if discriminant b c d e <> 0 then
                                    let k = Expression.FromInt32
                                    yield! disagreements (x ** 4 + k b * x ** 3 + k c * x ** 2 + k d * x + k e) ]
            Expect.isEmpty (List.truncate 10 failures) $"{failures.Length} quartics disagree"

        testCase "repeated roots keep their multiplicity and stay real" <| fun _ ->
            let golden = (Math.Sqrt 5.0 - 1.0) / 2.0
            let cases =
                [ (x ** 2 + x - 1Q) ** 2, [ -golden - 1.0; -golden - 1.0; golden; golden ]
                  (x + 1Q) ** 3 * (x - 1Q), [ -1.0; -1.0; -1.0; 1.0 ] ]
            for factored, expected in cases do
                let actual = roots (Algebraic.expand factored) |> sortedFloats
                Expect.equal actual.Length 4 $"{Infix.format factored} has four roots"
                List.iter2 (fun (a: float) b -> Expect.floatClose Accuracy.high a b $"{Infix.format factored}") actual expected

        testCase "a quartic with q = 0 has exact roots" <| fun _ ->
            let found = roots (x ** 4 - x ** 2 - 1Q)
            Expect.equal found.Length 4 "x^4 - x^2 - 1 has four roots"
            for r in found do
                Expect.isFalse
                    (MathNet.Symbolics.Core.Structure.exists (function Approximation _ -> true | _ -> false) r)
                    $"{Infix.format r} is exact"

        testCase "a tiny resolvent root and a vanishing cube-root radicand match the reference" <| fun _ ->
            let tiny = 1Q / 2Q ** 30
            let failures =
                disagreements (x ** 4 + x ** 2 + tiny * x - 3Q / 4Q)
                @ disagreements (x ** 4 - 6Q * x ** 2 + x - 3Q)
            Expect.isEmpty failures "Both quartics agree with the reference"

        testCase "a float coefficient gives four real roots" <| fun _ ->
            let polynomial = x ** 4 + x ** 3 - ofFloat 3.5 * x ** 2 - x + 1Q
            Expect.equal (roots polynomial |> List.choose (fun r -> r.ToFloat()) |> List.length) 4
                "All four roots convert"
            Expect.isEmpty (disagreements polynomial) "The roots agree with the reference"

        testCase "a non-real pair closer than binary64 resolves stays non-real" <| fun _ ->
            let found = roots (Algebraic.expand ((x ** 2 - 2Q) * ((x - 1Q) ** 2 + 1Q / 2Q ** 200)))
            let real, nonReal = found |> List.partition (fun r -> (r.ToFloat()).IsSome)
            Expect.equal real.Length 2 "Exactly two roots convert"
            List.iter2 (fun (a: float) b -> Expect.isLessThanOrEqual (Math.Abs(a - b)) 1e-12 "A real root is ±sqrt 2")
                (sortedFloats real) [ -Math.Sqrt 2.0; Math.Sqrt 2.0 ]
            for r in nonReal do
                let z = r.ToComplex()
                Expect.isTrue (z.Imaginary <> 0.0 && Math.Abs(z.Real - 1.0) <= 1e-6)
                    $"{Infix.format r} is a non-real root near 1"
            Expect.equal nonReal.Length 2 "The other two roots are non-real"

        testCase "a resolvent root without a binary64 bracket leaves the quartic unresolved" <| fun _ ->
            // y^4 + y - Double.MaxValue/4: the float Cauchy bound of the resolvent is infinite.
            // y^4 + 2^-500 y - 2^500: the positive resolvent root lies below 2^-1074.
            // quarticSolve is checked directly: solveFor also rejects the NaN roots of an infinite z.
            for polynomial in [ x ** 4 + x - (2Q ** 1022 - 2Q ** 969); x ** 4 + x / 2Q ** 500 - 2Q ** 500 ] do
                Expect.isEmpty (quarticSolve (Polynomial.coefficients x polynomial))
                    $"{Infix.format polynomial} has no roots"
    ]
