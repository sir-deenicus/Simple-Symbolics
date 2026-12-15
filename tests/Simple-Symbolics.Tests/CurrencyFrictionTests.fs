module SimpleSymbolics.Tests.CurrencyFrictionTests

open System.Collections.Generic
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Core
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private rational n d = BigRational.FromBigInt n / BigRational.FromBigInt d
let private number n = Expr.Number(Expression.FromRational n)
let private usd = UnitExpr.BasicUnit UnitTypes.USD
let private scaled n = UnitExpr.Scale(Expression.FromRational n, usd)
let private quantity n unit = Expr.UnitExpr(number n, unit)
let private convert source target = Expr.ForcedUnitOutput(source, target)
let private evaluate expr = evalLive (Env.Create()) expr |> AVal.force
let private exact expected = function
    | ForcedUnitExpression(actual, _, _) -> Expression.simplify actual = Expression.FromRational expected
    | _ -> false

let private cases = gen {
    let! amount = Gen.choose(-1000, 1000)
    let! sourceN = Gen.choose(1, 20)
    let! sourceD = Gen.choose(1, 20)
    let! same = Gen.elements [true; false]
    let! targetN = Gen.choose(1, 20)
    let! targetD = Gen.choose(1, 20)
    let source = rational (bigint sourceN) (bigint sourceD)
    let target = if same then source else rational (bigint targetN) (bigint targetD)
    return rational (bigint amount) 10I, source, target
}

[<Tests>]
let tests =
    testList "Currency friction" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "currency conversion charges exactly once only for a different retained scale"
            (Prop.forAll (Arb.fromGen cases) (fun (amount, source, target) ->
                let factor = if source = target then 1N else rational 49I 50I
                let expected = amount * source / target * factor
                convert (quantity amount (scaled source)) (scaled target)
                |> evaluate |> exact expected))

        testCase "unknown currency basis is charged" <| fun _ ->
            let eur = scaled 2N
            let squared = quantity 4N (UnitExpr.Power(eur, 2))
            let root = Expr.FunctionCall("sqrt", [squared])
            Expect.isTrue (convert root eur |> evaluate |> exact (rational 49I 25I))
                "a square root without a retained basis takes the fee"

        testCase "a compound target pays once when a later currency differs" <| fun _ ->
            let input = Expr.ForcedCompoundUnitOutput(quantity 100N usd, [usd; scaled 2N])
            match evaluate input with
            | ForcedUnitCompoundExpr parts ->
                let total = parts |> List.sumBy (fun (count, (_, unit)) -> count * unit.Quantity)
                Expect.equal (Expression.simplify total) 98Q "the split totals 98 USD"
            | actual -> failtestf "Expected a compound result, got %A" actual

        testCase "a decimal feed rate does not charge its own currency" <| fun _ ->
            let rates = Dictionary<string, float>(dict ["EUR", 0.9137])
            let scale, unit = currencyDefinition rates "EUR"
            let eur = UnitExpr.Scale(scale, UnitExpr.BasicUnit unit)
            Expect.isTrue (convert (quantity 5N eur) eur |> evaluate |> exact 5N)
                "the same rate remains the same basis"

        testCase "currency per time is outside the fee" <| fun _ ->
            let second = UnitExpr.BasicUnit UnitTypes.S
            let source = UnitExpr.Divide(usd, second)
            let target = UnitExpr.Divide(scaled 2N, second)
            Expect.isTrue (convert (quantity 100N source) target |> evaluate |> exact 50N)
                "a rate is converted without the pure-currency fee"

        testCase "a direct currency display prints two decimals below a million and words from a million up" <| fun _ ->
            let env = Env.Create()
            let rows =
                [ "1.5 usd", "$1.50 (Currency)"
                  "-3 usd", "-$3.00 (Currency)"
                  "1.5 usd : usd", "$1.50"
                  "0.004 usd", "$0.00 (Currency)"
                  "1234.5 usd", "$1,234.50 (Currency)"
                  "1500000 usd", "$1.5 million (Currency)"
                  "12 usd", "$12.00 (Currency)" ]
            for source, expected in rows do
                Expect.equal ((parseIn env source |> eval env).PrettyPrint()) expected source
    ]
