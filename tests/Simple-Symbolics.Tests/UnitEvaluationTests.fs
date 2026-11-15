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
    ]
