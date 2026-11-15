module SimpleSymbolics.Tests.PiBindingTests

open System.Globalization
open Expecto
open FsCheck.FSharp
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Core
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private run env source =
    match parse env source with
    | Ok expr -> eval env expr
    | Error error -> failtestf "Cannot parse %s: %s" source error

let private coefficientCases = gen {
    let! n = Gen.choose(-20, 20)
    let! decimal = Gen.elements [false; true]
    let! exponent = Gen.elements [1; 2; 3]
    let! spaced = Gen.elements [false; true]
    let! bound = Gen.elements [false; true]
    let! numerator = Gen.choose(-5, 5)
    let! denominator = Gen.choose(1, 5)
    return n, decimal, exponent, spaced, bound, numerator, denominator
}

[<Tests>]
let tests =
    testList "Pi binding" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "number and pi evaluate as coefficient times the bound value to its exponent"
            (Prop.forAll (Arb.fromGen coefficientCases) (fun (n, decimal, exponent, spaced, bound, numerator, denominator) ->
                let env = Env.Create()
                let value =
                    if bound then
                        let v = Expression.FromRational (BigRational.FromInt numerator / BigRational.FromInt denominator)
                        env.Assign("pi", Expr.Number v)
                        v
                    else MathNet.Symbolics.Utils.Constants.pi
                let coefficient = if decimal then MathNet.Symbolics.Utils.ofFloat (float n + 0.5) else Expression.FromInt32 n
                let spelling = if decimal then (float n + 0.5).ToString("0.0", CultureInfo.InvariantCulture) else string n
                let suffix = if exponent = 1 then "" else $"^{exponent}"
                let input = spelling + (if spaced then " " else "") + "pi" + suffix
                match run env input with
                | PureExpression actual -> actual = coefficient * (value ** Expression.FromInt32 exponent)
                | _ -> false))

        testCase "fresh pi evaluates as a float and cosine" <| fun _ ->
            let env = Env.Create()
            Expect.equal ((run env "pi : float").PrettyPrint()) "3.14159" "pi rounded to float"
            Expect.equal (run env "cos(pi)") (PureExpression -1Q) "cosine of pi"

        testCase "solve target shadows its binding" <| fun _ ->
            let env = Env.Create()
            run env "x <- 3" |> ignore
            for target, source in ["x", "solve for x in x = 2"; "pi", "solve for pi in pi = 2"] do
                match run env source with
                | SolveResultExpression(_, variable, _, [{ Outcome = MathNet.Symbolics.Solving.SolveOutcome.ExactRoot root }]) ->
                    Expect.equal variable (Expression.Symbol target) "the target stays symbolic"
                    Expect.equal root 2Q "the equation is solved for the target"
                | result -> failtestf "Expected one exact root, got %A" result

        testCase "coefficient boundaries and a declared pi unit" <| fun _ ->
            let env = Env.Create()
            match run env "2 pi m" with
            | UnitExpression _ -> ()
            | result -> failtestf "Expected a quantity, got %A" result
            match run env "2 pizzas" with
            | UnitExpression _ -> ()
            | result -> failtestf "Expected a custom unit, got %A" result
            let customUnits = env.CurrentCustomUnits |> Seq.toList |> Set.ofList
            Expect.isTrue (Set.contains "pizzas" customUnits) "the custom unit was registered"
            Expect.isFalse (Set.contains "pi" customUnits) "pi was not introduced as a unit"
            match run env "1/2 pi" with
            | PureExpression actual -> Expect.equal actual (1Q / (2Q * MathNet.Symbolics.Utils.Constants.pi)) "the denominator includes the pi term"
            | result -> failtestf "Expected a scalar, got %A" result
            let custom = Env.Create()
            run custom "defunit: pi" |> ignore
            match run custom "2 pi" with
            | UnitExpression _ -> ()
            | result -> failtestf "A declared pi must remain a unit, got %A" result
    ]
