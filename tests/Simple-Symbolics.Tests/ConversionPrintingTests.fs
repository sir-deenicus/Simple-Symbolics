module SimpleSymbolics.Tests.ConversionPrintingTests

open Expecto
open FsCheck.FSharp
open MathNet.Symbolics
open MathNet.Symbolics.Core
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Eval

[<Tests>]
let tests =
    testList "Conversion printing" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "custom conversion targets print the count and label without a kind suffix"
            (Prop.forAll (Arb.fromGen (Gen.choose (-100000, 100000))) (fun count ->
                let custom = UnitExpr.BasicUnit (UnitTypes.Custom "widget")
                [custom, "widget"
                 UnitExpr.Scale(1000Q, custom), "kwidget"
                 UnitExpr.Scale(1 / 100Q, custom), "cwidget"
                 UnitExpr.Scale(1 / 1000Q, custom), "mwidget"]
                |> List.forall (fun (target, label) ->
                    let source = Expr.UnitExpr(Expr.Number(Expression.FromInt32 count), target)
                    let result = eval (Env.Create()) (Expr.ForcedUnitOutput(source, target))
                    result.PrettyPrint() = $"{count} {label}")))

        testCase "known metre conversion keeps exactly the Length suffix" <| fun _ ->
            let metre = UnitExpr.BasicUnit UnitTypes.M
            let source = Expr.UnitExpr(Expr.Number 2Q, metre)
            let result = eval (Env.Create()) (Expr.ForcedUnitOutput(source, metre))
            Expect.equal (result.PrettyPrint()) "2 m (Length)" "The kind suffix contains no option text"
    ]
