module SimpleSymbolics.Tests.UnitEvaluationTests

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
    ]
