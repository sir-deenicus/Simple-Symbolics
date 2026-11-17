module SimpleSymbolics.Tests.FactorTests

open System.Numerics
open Expecto
open FsCheck.FSharp
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Core
open SimpleSymbolics.MathLang.Parser

let private variables = [ V "a"; V "b"; V "c"; V "x"; V "y" ]

let private monomial coefficient exponents =
    List.map2 (fun variable exponent -> variable ** Expression.FromInt32 exponent) variables exponents
    |> List.fold (*) (Number coefficient)

let private commonFactorCase = gen {
    let exponents = Gen.listOfLength variables.Length (Gen.choose (0, 3))
    let! coefficient, sharedExponents =
        Gen.frequency [
            1, Gen.constant (1N, List.replicate variables.Length 0)
            3, gen {
                let! numerator = Gen.choose (1, 9)
                let! denominator = Gen.choose (1, 9)
                let! powers = exponents
                return BigRational.FromIntFraction(numerator, denominator), powers
            }
        ]
    let! count = Gen.choose (2, 5)
    let! vectors =
        Gen.listOfLength count exponents
        |> Gen.filter (fun vectors -> Set.count (Set.ofList vectors) = count)
    // Subtracting coordinate minima preserves distinct vectors and gives each variable an absent witness.
    let minima = vectors |> List.transpose |> List.map List.min
    let cofactorExponents = vectors |> List.map (fun vector -> List.map2 (-) vector minima)
    let! magnitudes = Gen.listOfLength count (Gen.choose (1, 9))
    let! allNegative = Gen.elements [ true; false; false ]
    let! signs = Gen.listOfLength count (Gen.elements [ -1; 1 ])
    let divisor = magnitudes |> List.map bigint |> List.reduce (fun a b -> BigInteger.GreatestCommonDivisor(a, b)) |> int
    let coefficients =
        List.map2 (fun magnitude sign -> (if allNegative then -magnitude else sign * magnitude) / divisor) magnitudes signs
    let knownFactor = monomial coefficient sharedExponents
    let expectedFactor = if List.forall (fun n -> n < 0) coefficients then -knownFactor else knownFactor
    let input =
        List.map2 (fun n powers -> knownFactor * monomial (BigRational.FromInt n) powers) coefficients cofactorExponents
        |> List.sum
        |> Algebraic.expand
    return input, expectedFactor
}

[<Tests>]
let tests =
    testList "Common factor extraction" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "rational coefficient and shared powers match an independent monomial model"
            (Prop.forAll (Arb.fromGen commonFactorCase) (fun (input, expectedFactor) ->
                match Algebraic.commonFactor input with
                | None -> expectedFactor = 1Q
                | Some (factor, cofactor) ->
                    expectedFactor <> 1Q
                    && factor = expectedFactor
                    && Algebraic.expand (factor * cofactor) = input))

        testCase "factor builtin retains the rational factor and every cofactor term" <| fun _ ->
            let a, b, d = V "a", V "b", V "d"
            let coefficient = 43Q / 40Q
            Expect.equal (applyBuiltin "factor" [ a * coefficient + b * coefficient + d * coefficient ])
                (coefficient * (a + b + d)) "43/40 is common to all three terms"

        testCase "factor builtin reports no common factor after expansion" <| fun _ ->
            let a, b, c, d, x, y = V "a", V "b", V "c", V "d", V "x", V "y"
            let message = "factor: no factor is common to every term; name one variable, as in factor(p, x)"
            for input in [ x ** 2Q + 2Q * x * y + y ** 2Q; c * (a + b) + d * (a + b) ] do
                let error =
                    try
                        applyBuiltin "factor" [ input ] |> ignore
                        None
                    with ex -> Some ex.Message
                Expect.equal error (Some message) "the expansion is not returned as a successful factorization"

        testCase "factor builtin preserves univariate rational root factoring" <| fun _ ->
            let x = V "x"
            Expect.equal (applyBuiltin "factor" [ 2Q * x ** 2Q - 2Q ])
                (2Q * (x - 1Q) * (x + 1Q)) "the single-variable path keeps both rational linear factors"

        testCase "consolidation divides unexpanded terms before expanding the cofactor" <| fun _ ->
            let a, b, c, d = V "a", V "b", V "c", V "d"
            Expect.equal (Algebraic.consolidateSums2 (c * (a + b) + d * (a + b)))
                (Product [ a + b; c + d ]) "the grouped common factor cancels without uncancelled quotients"
    ]
