module SimpleSymbolics.Tests.ScaleWordTests

open System
open Expecto
open FsCheck.FSharp
open MathNet.Symbolics
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

let private scaleCases = gen {
    let! word, exponent =
        Gen.elements ["million", 6; "billion", 9; "trillion", 12; "quadrillion", 15; "quintillion", 18; "sextillion", 21
                      "septillion", 24; "octillion", 27; "nonillion", 30; "decillion", 33]
    let! coefficient = Gen.choose (1, 9)
    let! suffix = Gen.elements [""; "s"]
    let spelling = word + suffix
    let! uppercase = Gen.arrayOfLength spelling.Length (Gen.elements [false; true])
    let mixedCase = spelling |> String.mapi (fun i c -> if uppercase[i] then Char.ToUpperInvariant c else c)
    return coefficient, word, exponent, mixedCase
}

[<Tests>]
let tests =
    let state = parseStateOf (Env.Create())
    testList "Scale words" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "only a whole scale word multiplies the coefficient"
            (Prop.forAll (Arb.fromGen scaleCases) (fun (coefficient, word, exponent, spelling) ->
                let parseWord token = parseLine state $"{coefficient} {token}" |> fst
                let scaled = Expression.FromInteger (bigint coefficient * pown 10I exponent)
                Expect.equal (parseWord spelling) (Expr.Number scaled) "Standalone scale word"
                let unit = UnitExpr.BasicUnit (Custom (word + "seconds"))
                Expect.equal (parseWord (word + "seconds"))
                    (Expr.UnitExpr(Expr.Number (Expression.FromInt32 coefficient), unit)) "Longer custom unit"))
    ]
