// Smoke tests for Complex.Pow.
// Run from the Simple-Symbolics project directory:
// dotnet fsi Lab/complex-pow-smoke.fsx

#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.77"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "../bin/Debug/net8/Simple-Symbolics.dll"

open System
open MathNet.Symbolics
open MathNet.Symbolics.NumberProperties

type SymbolicComplex = MathNet.Symbolics.Complex

let integer value = Expression.FromInt32 value

let rational numerator denominator =
    integer numerator / integer denominator

let assertComplex
    label
    (expected: SymbolicComplex)
    (actual: SymbolicComplex)
    =
    if actual <> expected then
        failwithf
            "%s: expected (%O, %O), got (%O, %O)"
            label
            expected.Real
            expected.Imaginary
            actual.Real
            actual.Imaginary

let assertApprox
    label
    expectedReal
    expectedImaginary
    (actual: SymbolicComplex)
    =
    match actual.Real.ToFloat(), actual.Imaginary.ToFloat() with
    | Some real, Some imaginary
        when abs (real - expectedReal) < 1e-10
             && abs (imaginary - expectedImaginary) < 1e-10 ->
        ()
    | Some real, Some imaginary ->
        failwithf
            "%s: expected %.12g + %.12gi, got %.12g + %.12gi"
            label
            expectedReal
            expectedImaginary
            real
            imaginary
    | _ ->
        failwithf
            "%s: result was not numerically evaluable: (%O, %O)"
            label
            actual.Real
            actual.Imaginary

assertComplex
    "i^-1"
    (new SymbolicComplex(integer 0, integer -1))
    (SymbolicComplex.Pow(SymbolicComplex.i, -1))

assertComplex
    "i^-2"
    (new SymbolicComplex(integer -1, integer 0))
    (SymbolicComplex.Pow(SymbolicComplex.i, -2))

assertComplex
    "i^-3"
    (new SymbolicComplex(integer 0, integer 1))
    (SymbolicComplex.Pow(SymbolicComplex.i, -3))

assertComplex
    "i^Int32.MinValue"
    SymbolicComplex.One
    (SymbolicComplex.Pow(SymbolicComplex.i, Int32.MinValue))

assertComplex
    "(2+3i)^2"
    (new SymbolicComplex(integer -5, integer 12))
    (SymbolicComplex.Pow(
        new SymbolicComplex(integer 2, integer 3),
        2
    ))

assertComplex
    "(2+3i)^-1"
    (new SymbolicComplex(rational 2 13, rational -3 13))
    (SymbolicComplex.Pow(
        new SymbolicComplex(integer 2, integer 3),
        -1
    ))

assertApprox
    "i^(3/2)"
    (-sqrt 0.5)
    (sqrt 0.5)
    (SymbolicComplex.Pow(SymbolicComplex.i, rational 3 2))

assertApprox
    "(-i)^(3/2)"
    (-sqrt 0.5)
    (-sqrt 0.5)
    (SymbolicComplex.Pow(
        new SymbolicComplex(integer 0, integer -1),
        rational 3 2
    ))

assertApprox
    "(-8)^(2/3)"
    -2.0
    (2.0 * sqrt 3.0)
    (SymbolicComplex.Pow(
        new SymbolicComplex(integer -8),
        rational 2 3
    ))

let zeroToZero =
    SymbolicComplex.Pow(SymbolicComplex.Zero, 0)

if zeroToZero.Real <> Operators.undefined then
    failwithf "0^0 changed: %O" zeroToZero.Real

let zeroToNegative =
    SymbolicComplex.Pow(SymbolicComplex.Zero, -1)

if zeroToNegative.Real <> Operators.complexInfinity then
    failwithf "0^-1 changed: %O" zeroToNegative.Real

printfn "Complex.Pow smoke tests passed."
