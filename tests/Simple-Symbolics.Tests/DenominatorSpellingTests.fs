module SimpleSymbolics.Tests.DenominatorSpellingTests

open System
open Expecto
open FsCheck.FSharp
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Core
open MathNet.Symbolics.LinearAlgebra

let private x, y, delta = V "x", V "y", V "delta"

let private fullSimplify = Expression.fullSimplify

let private negativePowerBases e =
    Structure.collectAllDistinct (function Power (b, Number n) when n.IsNegative -> Some b | _ -> None) e

/// Every atom, and so every generated polynomial, is positive for positive x and y.
let private atom = gen {
    let! c = Gen.choose (1, 3)
    let! variablePart = Gen.elements [ x; y; x ** 2Q; x * y ]
    return variablePart + Expression.FromInt32 c
}

/// A compact spelling of a polynomial, which differs from Algebraic.expand of the polynomial.
let private polynomial =
    Gen.oneof [
        Gen.map2 (*) atom atom
        Gen.map2 (fun a c -> a ** 2Q + Expression.FromInt32 c) atom (Gen.choose (1, 3))
        Gen.map3 (fun a b c -> a * b + c) atom atom atom ]

let private reciprocal s = gen {
    let! numerator = Gen.elements [ 1Q; 2Q; -1Q; x; y; x * y ]
    let! denominator = Gen.elements [ s; s ** 2Q; s ** 3Q; sqrt s ]
    return numerator / denominator
}

let private furtherTerm pool = gen {
    let! p = Gen.elements pool
    let! spelling = Gen.elements [ p; Algebraic.expand p ]
    return! Gen.frequency [ 4, reciprocal spelling; 1, Gen.constant (sqrt spelling); 1, Gen.constant (ln spelling) ]
}

/// A sum holding the reciprocal of a polynomial in its compact spelling and in its expansion,
/// with two sample points (x, y) in [1/2, 2] x [1/2, 2].
let private spellingCase = gen {
    let! poolSize = Gen.choose (1, 2)
    let! pool = Gen.listOfLength poolSize polynomial
    let! compact = reciprocal pool.Head
    let! expanded = reciprocal (Algebraic.expand pool.Head)
    let! furtherCount = Gen.choose (0, 2)
    let! further = Gen.listOfLength furtherCount (furtherTerm pool)
    let coordinate = Gen.choose (0, 1000) |> Gen.map (fun k -> 0.5 + 1.5 * float k / 1000.0)
    let! points = Gen.listOfLength 2 (Gen.zip coordinate coordinate)
    return List.sum (compact :: expanded :: further), points
}

let private valueAt (px, py) e =
    match Evaluate.evaluate (dict [ "x", FloatingPoint.Real px; "y", FloatingPoint.Real py ]) e with
    | FloatingPoint.Real r -> r
    | _ -> nan

let private close (u: float) v = Math.Abs (u - v) <= 1e-9 * Math.Max (1.0, Math.Max (Math.Abs u, Math.Abs v))

let private holds node e = Structure.collectAllDistinct (fun n -> if n = node then Some n else None) e <> []

/// Two spellings of the polynomial x^2 + 2*x + 2 in denominators.
let private twoSpellings = 1Q / ((x + 1Q) ** 2Q + 1Q) + 1Q / (x ** 2Q + 2Q * x + 2Q)

[<Tests>]
let tests =
    testList "Denominator spellings in fullSimplify" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "fullSimplify keeps the value and leaves one spelling per expanded denominator base"
            (Prop.forAll (Arb.fromGen spellingCase) (fun (e, points) ->
                let r = fullSimplify e
                let expansions = negativePowerBases r |> List.map Algebraic.expand
                List.forall (fun p -> close (valueAt p e) (valueAt p r)) points
                && (List.distinct expansions).Length = expansions.Length))

        testCase "an inverse entry over an unexpanded determinant reduces to the expanded determinant" <| fun _ ->
            let entry = (Matrix.inverse (Matrix [ [ 2Q; delta + 2Q ]; [ delta + 2Q; delta ** 2Q + 2Q * delta + 2Q ] ])).[0, 0]
            Expect.equal (fullSimplify entry) (2Q / delta ** 2Q + 2Q / delta + 1Q) "entry [0,0]"

        testCase "bases with constant expansions, spellings outside powers and nested spellings" <| fun _ ->
            Expect.equal (fullSimplify (y + 1Q / ((x + 1Q) ** 2Q - x ** 2Q - 2Q * x))) (y + 1Q) "base expands to 1"
            Expect.equal (fullSimplify (y + 1Q / ((x + 1Q) ** 2Q - x ** 2Q - 2Q * x - 1Q))) ComplexInfinity
                "base expands to 0"
            let d = (delta + 2Q) ** 2Q + 2Q * (2Q + 2Q * delta + delta ** 2Q)
            let expansion = Algebraic.expand d
            Expect.equal (fullSimplify (sqrt d + 1Q / d)) (sqrt expansion + 1Q / expansion) "sqrt(D) + 1/D"
            let c = (x + 1Q) ** 2Q - 1Q
            let nested = fullSimplify (1Q / ((y + 1Q) ** 2Q + 1Q / c) + 1Q / (y ** 2Q + 2Q * y + 1Q + 1Q / c))
            Expect.hasLength (negativePowerBases nested) 1 "one negative-power base after nested spellings"

        testCase "bases holding an interval, a parameter or a tuple" <| fun _ ->
            for e in [ y + 1Q / (x + Interval (1Q, 2Q)); y + 1Q / (x + Parameter "a"); y + 1Q / (x + Tupled [ y; V "z" ]) ] do
                fullSimplify e |> ignore

        testCase "max(x, y) beside two spellings of one base is kept" <| fun _ ->
            let node = FunctionN (Max, [ x; y ])
            Expect.isTrue (holds node (fullSimplify (node + twoSpellings))) "max(x, y) in the result"
    ]
