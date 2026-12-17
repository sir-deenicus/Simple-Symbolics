module SimpleSymbolics.Tests.UnitEvaluationTests

open System.Globalization
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Core
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Eval

let private rational (numerator: int) (denominator: int) =
    BigRational.FromBigInt (bigint numerator) / BigRational.FromBigInt (bigint denominator)

let private unitValue coefficient unitType =
    Expr.UnitExpr(Expr.Number(Expression.FromRational coefficient), UnitExpr.BasicUnit unitType)

let private mismatches = gen {
    let dimensions = [UnitTypes.M; UnitTypes.G; UnitTypes.S; UnitTypes.Bits]
    let! source = Gen.elements dimensions
    let! target = dimensions |> List.filter ((<>) source) |> Gen.elements
    let! numerator = Gen.choose (1, 20)
    let! denominator = Gen.choose (1, 20)
    return source, target, rational numerator denominator
}

let private bindingChanges = gen {
    let! length = Gen.choose (2, 8)
    let! denominator = Gen.choose (1, 20)
    let! start = Gen.choose (1, 20)
    let! increments = Gen.listOfLength (length - 1) (Gen.choose (1, 20))
    let! descending = Gen.elements [false; true]
    let values = List.scan (+) start increments |> List.map (fun n -> rational n denominator)
    return if descending then List.rev values else values
}

let private signedMetres = gen {
    let! sign = Gen.elements [-1; 1]
    let! numerator = Gen.choose (1, 2000)
    let! denominator = Gen.choose (1, 50)
    return rational (sign * numerator) denominator
}

let private feetAndInches (source: Expr) =
    let targets = [UnitExpr.BasicUnit UnitTypes.Ft; UnitExpr.Scale(Expression.FromRational(rational 1 12), UnitExpr.BasicUnit UnitTypes.Ft)]
    evalLive (Env.Create()) (Expr.ForcedCompoundUnitOutput(source, targets)) |> AVal.force

// The whole feet and the inches left over when `metres` (positive) is split, by exact arithmetic.
let private splitModel (metres: BigRational) =
    let feet = metres / rational 381 1250
    let whole = BigRational.FromBigInt (System.Numerics.BigInteger.Divide(feet.Numerator, feet.Denominator))
    whole, (feet - whole) * rational 12 1

[<Tests>]
let tests =
    testList "Unit evaluation" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "mismatched units fail during evaluation in every statement form"
            (Prop.forAll (Arb.fromGen mismatches) (fun (source, target, coefficient) ->
                let quantity = unitValue coefficient source
                let sum = Expr.Add(quantity, unitValue coefficient target)
                [sum
                 Expr.Assign("x", sum)
                 Expr.ForcedUnitOutput(quantity, UnitExpr.BasicUnit target)
                 Expr.ForcedCompoundUnitOutput(quantity, [UnitExpr.BasicUnit target; UnitExpr.BasicUnit source])]
                |> List.forall (fun statement ->
                    match evalLive (Env.Create()) statement |> AVal.force with
                    | EvaluationError _ -> true
                    | _ -> false)))

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "retained compound conversions preserve the updated metre quantity"
            (Prop.forAll (Arb.fromGen bindingChanges) (fun values ->
                let env = Env.Create()
                let source = Expr.UnitExpr(Expr.Variable(Expression.Symbol "a"), UnitExpr.BasicUnit UnitTypes.M)
                let targets = [UnitExpr.BasicUnit UnitTypes.Ft; UnitExpr.Scale(Expression.FromRational(rational 1 12), UnitExpr.BasicUnit UnitTypes.Ft)]
                let live = evalLive env (Expr.ForcedCompoundUnitOutput(source, targets))
                AVal.force live |> ignore
                values |> List.forall (fun metres ->
                    env.Assign("a", Expr.Number(Expression.FromRational metres))
                    match AVal.force live with
                    | ForcedUnitCompoundExpr [(feet, _); (inches, _)] ->
                        match feet, inches with
                        | Expression.Number feet, Expression.Number inches ->
                            feet * rational 381 1250 + inches * rational 127 5000 = metres
                        | _ -> false
                    | _ -> false)))

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "a negative compound split is the split of the magnitude with one sign in front"
            (Prop.forAll (Arb.fromGen signedMetres) (fun metres ->
                let negative = metres < rational 0 1
                let magnitude = if negative then -metres else metres
                let wholeFeet, inches = splitModel magnitude
                let printed value = (feetAndInches (unitValue value UnitTypes.M)).PrettyPrint()
                match feetAndInches (unitValue metres UnitTypes.M) with
                | ForcedUnitCompoundExpr [(Expression.Number feet, _); (Expression.Number leftover, _)] ->
                    let signOf (n: BigRational) = if negative then n <= rational 0 1 else n >= rational 0 1
                    let minuses (s: string) = s |> Seq.filter ((=) '-') |> Seq.length
                    feet * rational 381 1250 + leftover * rational 127 5000 = metres
                    && signOf feet && signOf leftover
                    && abs feet = wholeFeet && abs leftover = inches
                    && printed metres = (if negative then "-" else "") + printed magnitude
                    && minuses (printed metres) = (if negative then 1 else 0)
                | _ -> false))

        test "the sign goes on the first component that is shown" {
            let feetOnly value = (feetAndInches (unitValue value UnitTypes.Ft)).PrettyPrint()
            Expect.equal (feetOnly (rational -1 1)) "-1 ft" "a whole negative foot"
            Expect.equal (feetOnly (rational -1 2)) "-6 in" "the zero feet are dropped and the inches take the sign"
        }

        test "Units.replace preserves dimension and display basis through abs" {
            let t = Expression.Symbol "t"
            let input = -3 * Units.km
            let actual = Units.replace [ t, input ] (Function(Abs, t))
            Expect.equal actual.Quantity 3000Q "magnitude in base unit"
            Expect.equal actual.Unit Units.meter.Unit "dimension preserved"
            Expect.equal actual.DisplayBasis input.DisplayBasis "display basis preserved"
        }

        test "Units.replace delegates power 1/2 to Units.Sqrt" {
            let t = Expression.Symbol "t"
            let scaledSquare = Units.replace [ t, 4 * Units.cm ** 2 ] (t ** (1Q / 2Q))
            Expect.equal (scaledSquare.Quantity, scaledSquare.Unit) ((2 * Units.cm).Quantity, Units.meter.Unit) "sqrt(4 cm^2) = 2 cm"
            let nonSquare = Units.replace [ t, 3 * Units.meter ] (t ** (1Q / 2Q))
            let expected = Units.Units.Sqrt (3 * Units.meter)
            Expect.equal (nonSquare.Quantity, nonSquare.Unit) (expected.Quantity, expected.Unit) "sqrt(3 m) = sqrt(3) m^(1/2)"
        }

        test "Units.replace evaluates a substituted dimensionless exponent" {
            let t = Expression.Symbol "t"
            let n = Expression.Symbol "n"
            let ratio = (5 * Units.meter) / (2 * Units.meter)
            let actual = Units.replace [ t, 3 * Units.meter; n, ratio ] (t ** Function(Floor, n))
            Expect.equal (actual.Quantity, actual.Unit) (9Q, Units.meter.Unit ** 2) "(3 m)^floor(5/2) = 9 m^2"
        }

        test "Units.replace respects bound variables while substituting free parameters in binding heads" {
            let x = Expression.Symbol "x"
            let t = Expression.Symbol "t"
            let three = (3 * Units.meter) / Units.meter
            let shadowed = Units.replace [ x, three ] (Utils.diff x (x ** 2Q))
            Expect.equal (shadowed.Quantity, shadowed.Unit) (Expression.simplify (Utils.diff x (x ** 2Q)), 1Q) "bound variable and shadowed body stay unchanged"
            let withFree = Units.replace [ t, three ] (Utils.diff x (t * x))
            Expect.equal (withFree.Quantity, withFree.Unit) (Expression.simplify (Utils.diff x (3Q * x)), 1Q) "free parameter substitutes inside derivative body"
        }

        test "Units.replace rejects invalid unit-bearing arguments and non-numeric unit exponents" {
            let t = Expression.Symbol "t"
            let n = Expression.Symbol "n"
            let length = 3 * Units.meter
            Expect.throws (fun () -> Units.replace [ t, length ] (Function(Sin, t)) |> ignore) "unit-bearing function argument fails"
            Expect.throws (fun () -> Units.replace [ t, length ] (2Q ** t) |> ignore) "unit-bearing exponent fails"
            Expect.throws (fun () -> Units.replace [ t, length ] (FunctionN(Function.Log, [ t; 4Q ])) |> ignore) "unit-bearing log slot fails"
            Expect.throws (fun () -> Units.replace [ t, length ] (t ** n) |> ignore) "symbolic exponent on unit-bearing base fails"
            let dimensionlessPower = Units.replace [ t, Units.Units(2Q, 1Q) ] (t ** n)
            Expect.equal (dimensionlessPower.Quantity, dimensionlessPower.Unit) (2Q ** n, 1Q) "symbolic exponent on dimensionless base succeeds"
        }

        test "Units.replace evaluates min and max over matching quantities and rejects mismatched units" {
            let x = Expression.Symbol "x"
            let y = Expression.Symbol "y"
            let a = Expression.Symbol "a"

            let minDimless = Units.replace [ x, Units.Units(5Q, 1Q); y, Units.Units(3Q, 1Q) ] (FunctionN(Min, [ x; y ]))
            Expect.equal (minDimless.Quantity, minDimless.Unit) (3Q, 1Q) "min of dimensionless values"
            let maxDimless = Units.replace [ x, Units.Units(5Q, 1Q); y, Units.Units(3Q, 1Q) ] (FunctionN(Max, [ x; y ]))
            Expect.equal (maxDimless.Quantity, maxDimless.Unit) (5Q, 1Q) "max of dimensionless values"

            let threeM = 3 * Units.meter
            let minMeters = Units.replace [ x, 5 * Units.meter; y, threeM ] (FunctionN(Min, [ x; y ]))
            Expect.equal (minMeters.Quantity, minMeters.Unit, minMeters.DisplayBasis) (3Q, Units.meter.Unit, threeM.DisplayBasis) "min(5 m, 3 m) = 3 m"

            let oneKm = 1 * Units.km
            let fiveHundredM = 500 * Units.meter
            let minMixedScale = Units.replace [ x, oneKm; y, fiveHundredM ] (FunctionN(Min, [ x; y ]))
            Expect.equal (minMixedScale.Quantity, minMixedScale.Unit, minMixedScale.DisplayBasis) (500Q, Units.meter.Unit, fiveHundredM.DisplayBasis) "min(1 km, 500 m) = 500 m"
            let maxMixedScale = Units.replace [ x, oneKm; y, fiveHundredM ] (FunctionN(Max, [ x; y ]))
            Expect.equal (maxMixedScale.Quantity, maxMixedScale.Unit, maxMixedScale.DisplayBasis) (1000Q, Units.meter.Unit, oneKm.DisplayBasis) "max(1 km, 500 m) = 1 km"

            Expect.throws (fun () -> Units.replace [ x, Units.Units(5Q, 1Q); y, threeM ] (FunctionN(Min, [ x; y ])) |> ignore) "mixing dimensionless and unit-bearing min fails"
            Expect.throws (fun () -> Units.replace [ x, 5 * Units.meter; y, 3 * Units.sec ] (FunctionN(Max, [ x; y ])) |> ignore) "mixing incompatible dimensions in max fails"

            let nonReal = Units.replace [ x, Units.Units(Constant Constant.I, 1Q) ] (FunctionN(Min, [ x; 3Q ]))
            Expect.equal (nonReal.Quantity, nonReal.Unit) (FunctionN(Min, [ Constant Constant.I; 3Q ]), 1Q) "non-real argument stays unevaluated"

            let symbolic = Units.replace [ y, a * Units.meter; x, threeM ] (FunctionN(Min, [ y; x ]))
            Expect.equal (symbolic.Quantity, symbolic.Unit) (FunctionN(Min, [ a; 3Q ]), Units.meter.Unit) "symbolic same-unit arguments stay unevaluated with shared unit"

            let bigLo = Expression.FromInteger 9007199254740992I * Units.meter
            let bigHi = Expression.FromInteger 9007199254740993I * Units.meter
            let exactMax = Units.replace [ x, bigLo; y, bigHi ] (FunctionN(Max, [ x; y ]))
            Expect.equal exactMax.Quantity bigHi.Quantity "exact rational max distinguishes adjacent 2^53 integers"
            let exactMin = Units.replace [ x, bigHi; y, bigLo ] (FunctionN(Min, [ x; y ]))
            Expect.equal exactMin.Quantity bigLo.Quantity "exact rational min distinguishes adjacent 2^53 integers"
        }

        test "Units.Pow keeps symbolic powers unexpanded and collapses fractional unit monomials" {
            let x = Expression.Symbol "x"

            let scaledPos = Units.Units.Pow((x + 1Q) * Units.cm, 40Q)
            Expect.equal scaledPos.Quantity (((x + 1Q) / 100Q) ** 40Q) "positive scaled symbolic power stays unexpanded"
            Expect.equal scaledPos.Unit (Units.meter.Unit ** 40) "positive scaled symbolic power dimension"
            Expect.isSome scaledPos.DisplayBasis "positive integer power retains display basis"

            let neg = Units.Units.Pow((x + 1Q) * Units.meter, -40Q)
            Expect.equal (neg.Quantity, neg.Unit) ((x + 1Q) ** (-40Q), Units.meter.Unit ** (-40)) "negative symbolic power stays unexpanded"

            let cubeRoot = Units.Units.Pow(8 * (Units.meter ** 3), 1Q / 3Q)
            Expect.equal (cubeRoot.Unit, cubeRoot.DisplayBasis) (Units.meter.Unit, None) "(8 m^3)^(1/3) collapses unit to meter without basis"

            let speedSq = (Units.meter / Units.sec) ** 2
            let speedRoot = Units.Units.Pow(speedSq, 1Q / 2Q)
            Expect.equal speedRoot.Unit (Units.meter / Units.sec).Unit "((m/s)^2)^(1/2) collapses compound unit to m/s"

            let zeroPow = Units.Units.Pow(Units.meter / Units.sec, 0Q)
            Expect.equal (zeroPow.Quantity, zeroPow.Unit) (1Q, 1Q) "(m/s)^0 is dimensionless 1"
        }

        test "Unit display and Units.Sqrt keep symbolic powers unexpanded and preserve principal roots" {
            let x = Expression.Symbol "x"
            let a = Expression.Symbol "a"
            let b = Expression.Symbol "b"
            let compact = (x + 1Q) ** (-40Q)
            let negPow = Units.Units.Pow((x + 1Q) * Units.meter, -40Q)
            let negBasis = Option.get negPow.DisplayBasis
            Expect.equal (Units.UnitDisplayBasis.coefficient negBasis negPow.Quantity) compact "coefficient keeps negative symbolic power unexpanded"
            Expect.equal (Units.UnitDisplay.roundedCoefficient 4 compact) (compact, "1/(x + 1)⁴⁰") "roundedCoefficient keeps negative symbolic power compact"
            Expect.equal (negPow.ToString()) "1/(x + 1)⁴⁰ 1/meters⁴⁰" "ToString keeps negative symbolic power compact"
            Expect.stringContains (Units.simplifyUnitDesc negPow) "/(x + 1)⁴⁰) " "simplifyUnitDesc keeps negative symbolic power compact"

            let negUsd = compact * Units.usd
            Expect.equal (Units.simplifyUnitDesc negUsd) "$1/(x + 1)⁴⁰ (Currency)" "USD simplifyUnitDesc keeps negative symbolic power compact"

            let scaledSum = a * Units.cm + b * Units.cm
            let cmBasis = Option.get scaledSum.DisplayBasis
            Expect.equal (Units.UnitDisplayBasis.coefficient cmBasis scaledSum.Quantity) (a + b) "scaled sum keeps unfactored coefficient in cm"

            let sqrtNegPow = Units.Units.Sqrt negPow
            Expect.equal (sqrtNegPow.Quantity, sqrtNegPow.Unit) (sqrt compact, Units.meter.Unit ** (-20)) "Units.Sqrt keeps negative symbolic power unexpanded under radical"

            let sqrtSquare = Units.Units.Sqrt((x * Units.meter) ** 2)
            Expect.equal (sqrtSquare.Quantity, sqrtSquare.Unit) (sqrt (x ** 2Q), Units.meter.Unit) "Units.Sqrt keeps symbolic square under radical for principal root"

            let sqrtSpeedSq = Units.Units.Sqrt(9 * (Units.meter / Units.sec) ** 2)
            Expect.equal (sqrtSpeedSq.Quantity, sqrtSpeedSq.Unit, sqrtSpeedSq.DisplayBasis) (3Q, (Units.meter / Units.sec).Unit, None) "Units.Sqrt extracts exact square root and collapses compound unit without basis"
        }
    ]

type private DollarCase =
    | Zero
    | SubMillion of negative: bool * dollars: int * cents: int
    | Large of negative: bool * whole: int * hundredths: int * scaleExp: int * scaleWord: string

let private signedDollarAmounts =
    let scaleChoices =
        Gen.elements [ 6, "million"; 9, "billion"; 12, "trillion"; 15, "quadrillion" ]
    Gen.frequency [
        1, Gen.constant Zero
        3, gen {
            let! negative = Gen.elements [ false; true ]
            let! dollars = Gen.choose (1, 999_999)
            return SubMillion(negative, dollars, 0)
        }
        3, gen {
            let! negative = Gen.elements [ false; true ]
            let! dollars = Gen.choose (0, 999_999)
            let! cents = Gen.choose (1, 99)
            return SubMillion(negative, dollars, cents)
        }
        3, gen {
            let! negative = Gen.elements [ false; true ]
            let! whole = Gen.choose (1, 999)
            let! hundredths = Gen.frequency [ 1, Gen.constant 0; 2, Gen.choose (1, 99) ]
            let! scaleExp, scaleWord = scaleChoices
            return Large(negative, whole, hundredths, scaleExp, scaleWord)
        }
    ]

let private dollarCaseModel = function
    | Zero ->
        0N, "$0.00 (Currency)", "\\$0.00 \\; (Currency)"
    | SubMillion(negative, dollars, cents) ->
        let mag = BigRational.FromBigInt(bigint dollars * 100I + bigint cents) / 100N
        let amount = if negative then -mag else mag
        let sign = if negative then "-" else ""
        let digits = dollars.ToString("#,0", CultureInfo.InvariantCulture) + sprintf ".%02d" cents
        amount, $"{sign}${digits} (Currency)", $"{sign}\\${digits} \\; (Currency)"
    | Large(negative, whole, hundredths, scaleExp, scaleWord) ->
        let mag = (bigint whole * 100I + bigint hundredths) * pown 10I (scaleExp - 2)
        let amount = BigRational.FromBigInt(if negative then -mag else mag)
        let sign = if negative then "-" else ""
        let numText =
            if hundredths = 0 then string whole
            elif hundredths % 10 = 0 then sprintf "%d.%d" whole (hundredths / 10)
            else sprintf "%d.%02d" whole hundredths
        amount, $"{sign}${numText} {scaleWord} (Currency)", $"{sign}\\${numText} \\; {scaleWord} \\; (Currency)"

[<Tests>]
let explicitDisplayFormatTests =
    testList "Explicit unit display format" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 150 }
            "signed finite dollar amounts match the model in LaTeX and infix modes"
            (Prop.forAll (Arb.fromGen signedDollarAmounts) (fun case ->
                let amount, expectedInfix, expectedLatex = dollarCaseModel case
                let u = Expression.FromRational amount * Units.usd
                let actualLatex = Units.simplifyUnitDescIn true u
                let actualInfix = Units.simplifyUnitDescIn false u
                actualLatex = expectedLatex
                && actualInfix = expectedInfix
                && actualInfix = Units.simplifyUnitDesc u))

        test "formatQuantityIn true groups sums and formats LaTeX quotient and spacing" {
            let a, b = Expression.Symbol "a", Expression.Symbol "b"
            let secLatex = LaTeX.format (Expression.Symbol "sec")
            let notation = Units.UnitDisplay.Quotient(Units.UnitDisplay.Named "W", Units.UnitDisplay.Named "sec")
            let actual =
                Units.UnitDisplay.formatQuantityIn true (Units.UnitDisplay.roundedCoefficientIn true 4) (a + b) notation
            Expect.equal actual ("\\left(" + LaTeX.format (a + b) + "\\right) \\; \\frac{W}{" + secLatex + "}")
                "sum coefficient grouped with \\left/\\right, separated by \\;, with \\frac notation"
        }

        test "roundedCoefficientIn true formats scientific notation with LaTeX times and power" {
            let actual = Units.UnitDisplay.roundedCoefficientIn true 4 (Utils.ofFloat 1.23e8)
            Expect.equal actual (Utils.ofFloat 1.23e8, "1.23 \\times {10}^{8}")
                "scientific notation uses \\times and LaTeX power without mutating ambient format"
        }

        test "roundedCoefficientIn true separates interval bounds with LaTeX spacing" {
            let intervalVal = Utils.intervalF (1.0 / 3.0) (2.0 / 3.0)
            let actual = Units.UnitDisplay.roundedCoefficientIn true 4 intervalVal
            Expect.equal actual (intervalVal, "[0.3333 \\; .. \\; 0.6667]")
                "interval bounds use LaTeX \\; spacing"
        }

        test "roundedCoefficientIn true keeps symbolic power unexpanded in LaTeX" {
            let x = Expression.Symbol "x"
            let compact = (x + 1Q) ** (-40Q)
            let shown, text = Units.UnitDisplay.roundedCoefficientIn true 4 compact
            Expect.equal shown compact "symbolic power stays unexpanded"
            Expect.equal text (LaTeX.format compact) "symbolic coefficient uses LaTeX.format"
        }

        test "simplifyUnitDescIn true escapes dollar sign without leading space or rewriting inner LaTeX spaces" {
            let x = Expression.Symbol "x"
            let compact = (x + 1Q) ** (-40Q)
            let actual = Units.simplifyUnitDescIn true (compact * Units.usd)
            Expect.equal actual ("\\$" + LaTeX.format compact + " \\; (Currency)")
                "USD symbolic amount prefixes \\$ without leading space and leaves inner LaTeX spaces intact"
            Expect.isFalse (actual.StartsWith(" ")) "no stray leading space before \\$"
        }

        test "simplifyUnitDescIn true formats inverse unit lookup and kind suffix with LaTeX spacing" {
            let secLatex = LaTeX.format (Expression.Symbol "sec")
            let actual = Units.simplifyUnitDescIn true (2 * Units.W / Units.sec)
            Expect.equal actual ("2 \\; \\frac{W}{" + secLatex + "} \\; (Inverse \\; Time \\; * Power)")
                "inverse lookup and kind suffix use LaTeX \\; spacing through similarUnitCandidates"
        }

        test "simplifyUnitDescIn true formats non-integer unit powers with LaTeX spacing and dimension" {
            let dim = Units.meter.Unit ** (1Q / 2Q)
            let actual = Units.simplifyUnitDescIn true (Units.Units(1Q / 3Q, dim))
            Expect.equal actual ("0.3333 \\; " + LaTeX.format dim)
                "fractional unit power fallback uses LaTeX \\; spacing and LaTeX.format u.Unit"
        }

        test "moneyCoefficientIn true formats million-scale currency rates with LaTeX spacing" {
            let policy =
                Units.moneyCoefficientIn true (Units.usd / Units.years).Unit (Units.UnitDisplay.roundedCoefficientIn true 4)
            let actual = policy 14_870_000Q
            Expect.equal actual (Utils.ofFloat 14_870_000.0, "14.87 \\; million")
                "million-scale money coefficient replaces spaces with \\;"
        }

        test "formatQuantityNotationIn true formats Dimension fallback with LaTeX spacing and dimension" {
            let dim = Units.meter.Unit ** (1Q / 2Q)
            let actual =
                Units.formatQuantityNotationIn true
                    (Units.UnitDisplay.roundedCoefficientIn true 4) (1Q / 3Q)
                    (Units.QuantityNotation.Dimension dim)
            Expect.equal actual ("0.3333 \\; " + LaTeX.format dim)
                "Dimension branch separates policy text and LaTeX.format dimension with \\;"
        }

        test "unitLabelIn true formats compound LaTeX quotient and escapes currency dollar sign" {
            let wPerS = UnitExpr.Divide(UnitExpr.BasicUnit UnitTypes.W, UnitExpr.BasicUnit UnitTypes.S)
            Expect.equal (unitLabelIn true wPerS) "\\frac{W}{s}" "compound unit label renders as LaTeX \\frac"
            Expect.equal (unitLabelIn true (UnitExpr.BasicUnit (UnitTypes.Custom "$"))) "\\text{\\$}"
                "currency dollar sign escapes inside \\text{...}"
        }
    ]