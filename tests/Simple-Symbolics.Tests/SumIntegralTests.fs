module SimpleSymbolics.Tests.SumIntegralTests

open System
open System.Threading
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Utils
open SimpleSymbolics.MathLang.Eval
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

let private now = DateTimeOffset(2026, 12, 15, 12, 0, 0, TimeSpan.Zero)
let private sessionWithLimit limit = Env.Create((fun () -> now), TimeZoneInfo.Utc, limit)

let private outcome env source =
    match parseStatement env source with
    | Ok statement -> evalLiveWithNotes env statement |> AVal.force
    | Error error -> failtestf "%s did not parse: %s" source error.Message

let private run env source = fst (outcome env source)

let private session setup =
    let env = sessionWithLimit Timeout.InfiniteTimeSpan
    for source in setup do
        match run env source with
        | EvaluationError message -> failtestf "%s failed: %s" source message
        | _ -> ()
    env

/// Compares printed values, with the expected text evaluated in a fresh session.
let private expectValue env source expected =
    Expect.equal ((run env source).PrettyPrint()) ((run (session []) expected).PrettyPrint()) source

let private expectHeld env source held = Expect.equal (run env source) (PureExpression held) source

let private expectError env source message = Expect.equal (run env source) (EvaluationError message) source

let private x, k = symbol "x", symbol "k"

let private cubics = gen {
    let! coefficients = Gen.listOfLength 4 (Gen.choose (-5, 5))
    let! upper = Gen.choose (0, 30)
    return coefficients, upper }

[<Tests>]
let tests =
    testList "Calculator sums and integrals" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "a symbolic sum of a cubic equals the direct sum at each upper bound"
            (Prop.forAll (Arb.fromGen cubics) (fun (coefficients, upper) ->
                let body = coefficients |> List.mapi (fun power c -> $"({c})*k^{power}") |> String.concat " + "
                let q (index: int) = coefficients |> List.mapi (fun power c -> bigint c * pown (bigint index) power) |> List.sum
                match run (session []) $"sum(1, n, k -> {body})" with
                | PureExpression closed ->
                    let atUpper = MathNet.Symbolics.Structure.substitute (symbol "n") (Expression.FromInt32 upper) closed
                    atUpper = Expression.FromInteger(List.sumBy q [ 1 .. upper ])
                | other -> failtestf "sum of %s gave %A" body other))

        testCase "a summand that depends on the index never takes a closed form's constant slot" <| fun _ ->
            let env = session []
            expectValue env "sum(0, 3, k -> k^k)" "33"
            expectValue env "sum(0, 3, k -> k*2^k)" "34"
            expectValue env "sum(1, 3, k -> k*sin(k))" "sin(1) + 2*sin(2) + 3*sin(3)"
            expectValue env "sum(0, 3, k -> ratio^k)" "1 + ratio + ratio^2 + ratio^3"

        testCase "a closed form passes the term limit and a sum without one stops at it" <| fun _ ->
            let env = session [ "quartic <- sum(1, n, k -> k^4)" ]
            let limitError = "sum of 100000 terms exceeds the 10000-term limit and has no closed form"
            expectValue env "sum(1, 100000, k -> k)" "5000050000"
            expectError env "sum(1, 100000, k -> k + k^4)" limitError
            run env "n <- 100000" |> ignore
            expectError env "quartic" limitError

        test "Expression.simplify keeps a sum or product of 10,001 terms held" {
            for held in [ summation k 1Q 10001Q k; products k 1Q 10001Q k ] do
                Expect.equal (Expression.simplify held) held "first count past the term limit"
        }

        test "a timed-out sum returns the held sum with one note" {
            let result, notes = outcome (sessionWithLimit TimeSpan.Zero) "sum(1, 10, k -> k^2)"
            Expect.equal result (PureExpression(summation k 1Q 10Q (k ** 2Q))) "held sum"
            Expect.hasLength notes 1 "one note"
        }

        testCase "a definite integral applies the fundamental theorem only when its checks pass" <| fun _ ->
            let env = session []
            expectHeld env "integrate(0, 1, x -> exp(rate*x))" (defintegral x 0Q 1Q (exp (symbol "rate" * x)))
            expectHeld env "integrate(0, 1, x -> exp(sin(1)*x))" (defintegral x 0Q 1Q (exp (sin 1Q * x)))
            expectValue env "integrate(0, 1, x -> a*x)" "a/2"
            expectHeld env "integrate(-1, 1, x -> 1/x^2)" (defintegral x (-1Q) 1Q (x ** -2Q))
            expectValue env "integrate(0, 1, x -> x^2)" "1/3"

        testCase "an integrand the integrator cannot finish stays held" <| fun _ ->
            let power = (x ** 2Q + x + 1Q) ** symbol "n"
            expectHeld (session []) "integrate(x, (x^2 + x + 1)^n)" (integral x power)
            Expect.equal (Integration.evalIntegral (integral x (abs x))) (integral x (abs x)) "abs"

        testCase "a bound is a value, directly or through a saved partial, not a function to follow into a cycle" <| fun _ ->
            let env = session [ "hi <- 1"; "hi(z) = total*z" ]
            expectValue env "total <- integrate(0, hi, x -> x)" "1/2"
            let saved = session [ "hi <- 3"; "hi(z) = total*z"; "fromOne <- sum(1)" ]
            expectValue saved "total <- (k -> k) |> fromOne(hi)" "6"

        testCase "partials and function operands" <| fun _ ->
            let env = session [ "square(t) = t^2"; "cube <- integrate(t, square)"; "x <- 2" ]
            expectValue env "square |> sum(1, 3)" "14"
            expectValue env "cube(3)" "9"
            expectError env "integrate(x, x^2)" "x is assigned; write open x to use x as a variable again"
    ]
