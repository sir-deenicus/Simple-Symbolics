module SimpleSymbolics.Tests.FunctionEvaluationTests

open System
open Expecto
open FsCheck.FSharp
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Core

let private x, y, k, beta = V "x", V "y", V "k", V "beta"

let private fullSimplify = Expression.fullSimplify

/// a = -1 is excluded because ln(-1) builds i*pi, and fullSimplify leaves e^(n*i*pi) unreduced.
let private integerLogCase = gen {
    let! n = Gen.choose (-20, 20)
    let! a =
        gen {
            let! p = Gen.choose (-9, 9) |> Gen.filter ((<>) 0)
            let! q = Gen.choose (1, 6)
            return BigRational.FromInt p / BigRational.FromInt q
        } |> Gen.filter ((<>) -1N)
    let! powerSpelling = Gen.elements [ false; true ]
    return n, a, powerSpelling
}

let private rationalPower (a: BigRational) (n: int) =
    let p = BigRational.PowN(a, Math.Abs n)
    if n < 0 then 1N / p else p

/// The unary functions that Operators.apply in MathNet.Symbolic.Ext sends to a smart constructor.
let private constructedFunctions =
    [ Abs; Exp; Ln; Log; Sin; Cos; Tan; Csc; Cot; Sec
      Sinh; Cosh; Tanh; Csch; Sech; Coth
      Asin; Acos; Atan; Acsc; Asec; Acot
      Asinh; Acosh; Atanh; Acsch; Asech; Acoth
      AiryAi; AiryAiPrime; AiryBi; AiryBiPrime ]

let private sampleArguments = [ -2Q; -1Q; -1Q/2Q; 0Q; 1Q/3Q; 1Q/2Q; 1Q; 2Q ]

let private evaluate e = Evaluate.evaluate (Collections.Generic.Dictionary()) e

[<Tests>]
let tests =
    testList "Function evaluation after substitution" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "exp of an integer multiple of a rational logarithm is the rational power"
            (Prop.forAll (Arb.fromGen integerLogCase) (fun (n, a, powerSpelling) ->
                let exponent = Expression.FromInt32 n * ln (Number a)
                let e = if powerSpelling then Constant Constant.E ** exponent else exp exponent
                fullSimplify e = Number (rationalPower a n)))

        testCase "rebuilt unary functions keep the floating-point value of the raw node" <| fun _ ->
            let mismatches =
                [ for f in constructedFunctions do
                    for a in sampleArguments do
                        let raw = Function(f, a)
                        match evaluate raw with
                        | FloatingPoint.Real expected when Double.IsFinite expected ->
                            let simplified = fullSimplify raw
                            let actual =
                                match evaluate simplified with
                                | FloatingPoint.Real r -> System.Numerics.Complex(r, 0.0)
                                | FloatingPoint.Complex c -> c
                                | _ -> System.Numerics.Complex(nan, nan)
                            if not ((actual - System.Numerics.Complex(expected, 0.0)).Magnitude <= 1e-9) then
                                yield $"{Infix.format raw} = {expected}, simplified to {Infix.format simplified}"
                        | _ -> () ]
            Expect.equal mismatches [] "fullSimplify changes the value of these nodes"

        testCase "substituted arguments evaluate exp and abs" <| fun _ ->
            Expect.equal (fullSimplify (replaceSymbols [ k, 0Q ] (exp (-beta * k)))) 1Q "exp(-beta*k) at k = 0"
            Expect.equal (fullSimplify (replaceSymbols [ k, 1Q ] (abs (k - 3Q)))) 2Q "|k - 3| at k = 1"

        testCase "a function without a smart constructor is rebuilt as a plain node" <| fun _ ->
            Expect.equal (fullSimplify (replaceSymbols [ k, y ] (Function(Floor, k)))) (Function(Floor, y)) "floor(y)"

        testCase "exponentials outside the integer-logarithm rule keep their value" <| fun _ ->
            let unchanged e = Expect.equal (fullSimplify e) e (Infix.format e)
            unchanged (exp (-2Q * ln x))
            unchanged (exp (Number 2147483648N * ln 2Q))
            unchanged (exp (Number 2147483648N * ln x))
            Expect.equal (fullSimplify (Function(Exp, Product [ 3Q; Function(Ln, NegativeInfinity) ])))
                PositiveInfinity "exp(3*ln(-infinity))"
            Expect.equal (fullSimplify (Function(Exp, Product [ -3Q; Function(Ln, 0Q) ])))
                PositiveInfinity "exp(-3*ln(0))"
    ]
