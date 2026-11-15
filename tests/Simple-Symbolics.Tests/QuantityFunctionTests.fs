module SimpleSymbolics.Tests.QuantityFunctionTests

open System
open System.Numerics
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.NumberProperties
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Eval

let private rational n d = BigRational.FromBigInt n / BigRational.FromBigInt d
let private number n = Expr.Number(Expression.FromRational n)
let private variable name = Expr.Variable(Expression.Symbol name)
let private quantity n unit = Expr.UnitExpr(number n, unit)
let private call name args = Expr.FunctionCall(name, args)

// The model rounds an integer quotient and its remainder, without Rational.round or doubles.
let private rounded (value: BigRational) places =
    let grid = BigInteger.Pow(10I, places)
    let numerator = BigInteger.Abs value.Numerator * grid
    let whole, remainder = BigInteger.DivRem(numerator, value.Denominator)
    let magnitude = if remainder * 2I >= value.Denominator then whole + 1I else whole
    rational (bigint value.Numerator.Sign * magnitude) grid

let private g = UnitExpr.BasicUnit UnitTypes.G
let private m = UnitExpr.BasicUnit UnitTypes.M
let private s = UnitExpr.BasicUnit UnitTypes.S
let private kg = UnitExpr.Scale(1000Q, g)
let private cm = UnitExpr.Scale(1Q / 100Q, m)

let private roundingCases = gen {
    let! numerator = Gen.choose(-5000, 5000)
    let! denominator = Gen.choose(1, 20)
    let! places = Gen.choose(0, 3)
    let! unit, scale, dimension =
        Gen.elements [ g, 1N, Units.gram.Unit
                       kg, 1000N, Units.gram.Unit
                       m, 1N, Units.meter.Unit
                       cm, rational 1I 100I, Units.meter.Unit
                       UnitExpr.Divide(kg, UnitExpr.Scale(3600Q, s)), rational 5I 18I, Units.gram.Unit / Units.sec.Unit ]
    return rational (bigint numerator) (bigint denominator), places, unit, scale, dimension
}

let private hasValue (expected: BigRational) (dimension: Expression) = function
    | UnitExpression value when value.Unit = dimension ->
        match Expression.toFloat value.Quantity with
        | Some actual ->
            let target = float expected
            // This is far below the smallest generated rounding grid after scaling.
            Double.IsFinite actual && abs(actual - target) <= 1e-10 * max 1.0 (abs target)
        | _ -> false
    | _ -> false

let private evaluate env expr = evalLive env expr |> AVal.force

[<Tests>]
let tests =
    testList "Quantity functions" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "round retains parsed scales through literals bindings and user functions"
            (Prop.forAll (Arb.fromGen roundingCases) (fun (coefficient, places, unit, scale, dimension) ->
                let input = quantity coefficient unit
                let precision = number (BigRational.FromInt places)
                let env = Env.Create()
                env.Assign("q", input)
                env.Define("r", ["x"], call "round" [variable "x"; precision])
                let expected = rounded coefficient places * scale
                [call "round" [input; precision]
                 call "round" [variable "q"; precision]
                 Expr.UserFunctionCall("r", [variable "q"])]
                |> List.forall (evaluate env >> hasValue expected dimension)))

        testCase "sqrt evaluates both metre and scaled square units" <| fun _ ->
            let env = Env.Create()
            for unit, expected in [m, 2N; cm, rational 1I 50I] do
                let input = quantity 4N (UnitExpr.Power(unit, 2))
                Expect.isTrue (evaluate env (call "sqrt" [input]) |> hasValue expected Units.meter.Unit)
                    "the root has the expected physical length"

        testCase "a retained live user function sees later coefficient bindings" <| fun _ ->
            let env = Env.Create()
            env.Define("r", ["x"], call "round" [variable "x"])
            let input = Expr.UnitExpr(variable "a", kg)
            let live = evalLive env (Expr.UserFunctionCall("r", [input]))
            AVal.force live |> ignore
            for coefficient, expected in [rational 5I 2I, 3000N; rational 7I 2I, 4000N] do
                env.Assign("a", number coefficient)
                Expect.isTrue (AVal.force live |> hasValue expected Units.gram.Unit)
                    "the same live result follows the updated binding"

        testCase "round uses the retained left basis after mixed-unit addition" <| fun _ ->
            let env = Env.Create()
            let a, b = quantity (rational 5I 2I) kg, quantity 100N g
            for input, expected in [Expr.Add(a, b), 3000N; Expr.Add(b, a), 2600N] do
                Expect.isTrue (evaluate env (call "round" [input]) |> hasValue expected Units.gram.Unit)
                    "the left basis determines the rounding unit"

        testCase "round ignores cancelled unit scales for dimensionless values" <| fun _ ->
            let input = Expr.Divide(quantity 250N cm, quantity 1N m)
            Expect.isTrue (evaluate (Env.Create()) (call "round" [input]) |> hasValue 3N 1Q)
                "the physical scalar 2.5 rounds to 3"

        testCase "quantity precision refuses a huge integer before conversion" <| fun _ ->
            let precision = number (BigRational.FromBigInt(BigInteger.Pow(2I, 80)))
            match evaluate (Env.Create()) (call "round" [quantity 1N kg; precision]) with
            | EvaluationError message ->
                Expect.equal message "round: the precision must be a dimensionless integer from 0 to 15"
                    "the quantity path reports its supported precision"
            | result -> failtestf "Expected a precision error, got %A" result
    ]
