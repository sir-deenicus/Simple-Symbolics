module SimpleSymbolics.Tests.QuantityFunctionTests

open System
open System.Globalization
open System.Numerics
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.NumberProperties
open MathNet.Symbolics.Utils
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private rational n d = BigRational.FromBigInt n / BigRational.FromBigInt d
let private number n = Expr.Number(Expression.FromRational n)
let private variable name = Expr.Variable(Expression.Symbol name)
let private quantity n unit = Expr.UnitExpr(number n, unit)
let private call name args = Expr.FunctionCall(name, args)

// The model rounds an integer quotient and its remainder, without Rational.round or doubles.
let rounded (value: BigRational) places =
    let grid = BigInteger.Pow(10I, places)
    let numerator = BigInteger.Abs value.Numerator * grid
    let whole, remainder = BigInteger.DivRem(numerator, value.Denominator)
    let magnitude = if remainder * 2I >= value.Denominator then whole + 1I else whole
    rational (bigint value.Numerator.Sign * magnitude) grid

let private g = UnitExpr.BasicUnit UnitTypes.G
let private m = UnitExpr.BasicUnit UnitTypes.M
let private s = UnitExpr.BasicUnit UnitTypes.S
let private kg = UnitExpr.Scale(1000Q, g)
let private km = UnitExpr.Scale(1000Q, m)
let private cm = UnitExpr.Scale(1Q / 100Q, m)
let private hr = UnitExpr.Scale(3600Q, s)

let private parsePrintedFloat (text: string) =
    let parseExponent (expText: string) =
        let trimmed =
            if expText.StartsWith "(" && expText.EndsWith ")" then expText.Substring(1, expText.Length - 2)
            else expText
        match Int32.TryParse(trimmed, NumberStyles.Integer, CultureInfo.InvariantCulture) with
        | true, exp -> Some exp
        | _ -> None
    match Double.TryParse(text, NumberStyles.Float, CultureInfo.InvariantCulture) with
    | true, value -> Some value
    | _ when text.StartsWith "10^" -> parseExponent (text.Substring 3) |> Option.map (fun e -> 10.0 ** float e)
    | _ when text.StartsWith "-10^" -> parseExponent (text.Substring 4) |> Option.map (fun e -> -(10.0 ** float e))
    | _ ->
        let marker = "*10^"
        let index = text.IndexOf(marker, StringComparison.Ordinal)
        if index < 0 then None
        else
            match Double.TryParse(text.Substring(0, index), NumberStyles.Float, CultureInfo.InvariantCulture),
                  parseExponent (text.Substring(index + marker.Length)) with
            | (true, mantissa), Some exp -> Some(mantissa * (10.0 ** float exp))
            | _ -> None

let private floatFormatCases = gen {
    let! kind = Gen.choose(0, 3)
    let! numerator = Gen.choose(-5000, 5000)
    let! denominator = Gen.choose(1, 30)
    let coeff = rational (bigint numerator) (bigint denominator)
    match kind with
    | 0 ->
        let! unit, label =
            Gen.elements [ m, "m"; g, "g"; s, "s"; km, "km"; cm, "cm"; kg, "kg"
                           UnitExpr.Divide(km, hr), "km/hr"; UnitExpr.Divide(m, s), "m/s" ]
        return quantity coeff unit, coeff, label
    | 1 ->
        // Magnitudes where plain display rescales (large base units or fractional scaled units).
        let! large = Gen.choose(1, 5000)
        let! sign = Gen.elements [-1; 1]
        let! unit, label = Gen.elements [ m, "m"; g, "g" ]
        let value = rational (bigint (sign * large) * 1000I) 1I
        return quantity value unit, value, label
    | 2 ->
        // Fractional scaled unit where plain display rescales downward.
        let! num = Gen.choose(1, 9)
        let! den = Gen.choose(2, 25)
        let! unit, label = Gen.elements [ km, "km"; kg, "kg" ]
        let value = rational (bigint num) (bigint den)
        return quantity value unit, value, label
    | _ ->
        // Mixed-unit sum where the left operand sets the display basis.
        let! rightNum = Gen.choose(-5000, 5000)
        let! rightDen = Gen.choose(1, 30)
        let right = rational (bigint rightNum) (bigint rightDen)
        let! leftUnit, rightUnit, label = Gen.elements [ km, m, "km"; kg, g, "kg" ]
        return Expr.Add(quantity coeff leftUnit, quantity right rightUnit), coeff + right / 1000N, label
}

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
                 Expr.Call(variable "r", [variable "q"])]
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
            let live = evalLive env (Expr.Call(variable "r", [input]))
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

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 150 }
            "float formatting keeps the written unit basis and rounds the exact coefficient to six significant digits"
            (Prop.forAll (Arb.fromGen floatFormatCases) (fun (expr, expectedCoeff, expectedLabel) ->
                match eval (Env.Create()) (Expr.FormatFloat expr) with
                | FormattedQuantity(FormattedCoefficient.Rounded _, Units.QuantityNotation.Display _) as result ->
                    let printed = result.PrettyPrint()
                    let split = printed.IndexOf ' '
                    if split <= 0 then false
                    else
                        let coeffText = printed.Substring(0, split)
                        let labelText = printed.Substring(split + 1)
                        labelText = expectedLabel
                        && match parsePrintedFloat coeffText with
                           | Some actual when Double.IsFinite actual ->
                               if expectedCoeff = 0N then actual = 0.0
                               else
                                   let target = float expectedCoeff
                                   abs(actual - target) <= 5e-6 * abs target + 1e-12
                           | _ -> false
                | _ -> false))

        testCase "float and eng formatting boundaries for quantities and scalars" <| fun _ ->
            let env = Env.Create()
            let run text = parseIn env text |> eval env
            match run "3/2 m/m : float" with
            | PureExpression _ as result -> Expect.equal (result.PrettyPrint()) "1.5" "cancelled ratio drops label and returns PureExpression"
            | other -> failtestf "Expected PureExpression for 3/2 m/m : float, got %A" other
            for input, expected in
                [ "1500000 : eng 1", "1.5 million"
                  "1500000 m / (1 m) : eng 1", "1.5 million"
                  "(1/3) km : eng 2", "0.33 km"
                  "-2000000 m : eng", "-2 million m"
                  "-1234 m : eng", "-1,000 m" ] do
                match run input with
                | FormattedQuantity(FormattedCoefficient.English _, _) as result ->
                    Expect.equal (result.PrettyPrint()) expected input
                | other -> failtestf "Expected an English-formatted quantity for %s, got %A" input other
            for input, expected in
                [ "sqrt(2 m^2) : float", "1.41421 meters"
                  "(1 km : mile) : float", "0.621371 mile" ] do
                match run input with
                | FormattedQuantity(FormattedCoefficient.Rounded _, _) as result ->
                    Expect.equal (result.PrettyPrint()) expected input
                | other -> failtestf "Expected a rounded quantity for %s, got %A" input other
            for input in
                [ "(1 m : ft in) : float"
                  "a m : eng"
                  "a : eng"
                  "(1 m + 1 kg) : float"
                  "100 : eng -1"
                  "100 m : eng -1"
                  "100 m : eng 16" ] do
                match run input with
                | EvaluationError _ -> ()
                | other -> failtestf "Expected EvaluationError for %s, got %A" input other
            let degBasis =
                { Units.UnitDisplayBasis.Scale = ofFloat (Math.PI / 180.0)
                  Units.UnitDisplayBasis.Dimension = 1Q
                  Units.UnitDisplayBasis.Notation = Units.UnitDisplay.Named "deg" }
            let thirtyDeg = 30Q * Units.Units.FromBasis degBasis
            let floatPolicy c = let s = Rational.round(c, sigDigits = 6) in s, fmt s
            Expect.equal (Units.formatQuantityWith floatPolicy thirtyDeg) "30 deg"
                "dimensionless named DisplayBasis is preserved"
    ]
