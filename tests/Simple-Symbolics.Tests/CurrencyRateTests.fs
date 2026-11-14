module SimpleSymbolics.Tests.CurrencyRateTests

open System
open System.Collections.Generic
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Numerics
open MathNet.Symbolics
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private rational numerator denominator =
    BigRational.FromBigInt numerator / BigRational.FromBigInt denominator

let private currencies = gen {
    let! code = Gen.elements ["EUR"; "GBP"; "JPY"; "NGN"]
    let! lowercase = Gen.elements [false; true]
    return code, if lowercase then code.ToLowerInvariant() else code
}

let private quantities = gen {
    let! numerator = Gen.choose (1, 20)
    let! denominator = Gen.choose (1, 20)
    return rational (bigint numerator) (bigint denominator)
}

let private currencyUnit code spelling (rate: float option) =
    let rates = Dictionary<string, float>()
    rate |> Option.iter (fun value -> rates.Add(code, value))
    let factor, unitType = currencyDefinition rates spelling
    UnitExpr.Scale(factor, UnitExpr.BasicUnit unitType)

let private usableRates = gen {
    let! code, spelling = currencies
    let! numerator = Gen.choose (1, 100)
    let! exponent = Gen.elements [0; 2; 28]
    let! quantity = quantities
    let denominator = pown 10I exponent
    return code, spelling, rational (bigint numerator) denominator,
           float numerator / float denominator, quantity
}

let private unavailableRates = gen {
    let! code, spelling = currencies
    let! quantity = quantities
    let! magnitude = Gen.choose (1, 100)
    let! prefix = Gen.elements [None; Some(Expression.FromInt32 1000); Some(Expression.FromRational(rational 1I 1000I))]
    return code, spelling, quantity, magnitude, prefix
}

let private namedError (code: string) statement =
    match evalLive (Env.Create()) statement |> AVal.force with
    | EvaluationError message -> message.Contains(code, StringComparison.Ordinal)
    | _ -> false

[<Tests>]
let tests =
    testList "Currency rates" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "usable rates preserve the exact USD quantity"
            (Prop.forAll (Arb.fromGen usableRates) (fun (code, spelling, rate, suppliedRate, quantity) ->
                let definition = currencyUnit code spelling (Some suppliedRate)
                let actual = unitExprToUnits (UnitExpr.Scale(Expression.FromRational quantity, definition))
                match actual.Quantity with
                | Expression.Number usd -> actual.Unit = Units.usd.Unit && usd * rate = quantity
                | _ -> false))

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "every unavailable rate fails with its currency code in source and target positions"
            (Prop.forAll (Arb.fromGen unavailableRates) (fun (code, spelling, quantity, magnitude, prefix) ->
                let invalid =
                    [None; Some 0.0; Some(-float magnitude); Some Double.NaN
                     Some Double.PositiveInfinity; Some Double.NegativeInfinity
                     Some(float magnitude * 1e-40); Some(float magnitude * 1e40)]
                let usd = UnitExpr.BasicUnit UnitTypes.USD
                let amount = Expr.Number(Expression.FromRational quantity)
                invalid |> List.forall (fun rate ->
                    let definition = currencyUnit code spelling rate
                    let target =
                        match prefix with
                        | Some scale -> UnitExpr.Scale(scale, definition)
                        | None -> definition
                    [Expr.UnitExpr(amount, target)
                     Expr.ForcedUnitOutput(Expr.UnitExpr(amount, usd), target)
                     Expr.ForcedCompoundUnitOutput(
                         Expr.UnitExpr(Expr.Variable(Expression.Symbol "unboundAmount"), usd), [usd; target])]
                    |> List.forall (namedError code))))
    ]