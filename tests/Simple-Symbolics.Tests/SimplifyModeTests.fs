module SimpleSymbolics.Tests.SimplifyModeTests

open Expecto
open FSharp.Data.Adaptive
open MathNet.Symbolics
open MathNet.Symbolics.Core
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private parsed env source =
    match parse env source with
    | Ok expression -> expression
    | Error error -> failtestf "Cannot parse %s: %s" source error

let private run env source = parsed env source |> evalLive env |> AVal.force

let private expandedSquare coefficient =
    let x = Expression.Symbol "x"
    let a = Expression.FromInt32 coefficient
    PureExpression(x ** 2Q + 2Q * a * x + a ** 2Q)

[<Tests>]
let tests =
    testList "Simplify modes" [
        testCase "mode keywords ignore bindings while the data expression remains live" <| fun _ ->
            let env = Env.Create()
            run env "full <- 7" |> ignore
            run env "a <- 1" |> ignore
            let live = parsed env "simplify((x+a)^2, full)" |> evalLive env
            Expect.equal (AVal.force live) (expandedSquare 1) "full is a keyword despite its binding"
            run env "a <- 3" |> ignore
            Expect.equal (AVal.force live) (expandedSquare 3) "the retained result follows its data binding"

            run env "f(full) = simplify((x+full)^2, full)" |> ignore
            Expect.equal (run env "f(2)") (expandedSquare 2) "substitution changes the data but keeps the mode"

            let unitEnv = Env.Create()
            run unitEnv "defunit:full" |> ignore
            Expect.equal (run unitEnv "simplify((x+1)^2, full)") (expandedSquare 1)
                "a declared unit cannot consume the mode keyword"

        testCase "invalid calls report supported modes and arity" <| fun _ ->
            for source, expected in ["simplify(x, xtra)", "light, full, or fuller"; "simplify(x, full, fuller)", "simplify expects 1 or 2 arguments"] do
                match parse (Env.Create()) source with
                | Error error -> Expect.stringContains error expected "the invalid call reports its supported syntax"
                | Ok expression -> failtestf "Expected an invalid simplify call to fail: %s parsed as %A" source expression
    ]
