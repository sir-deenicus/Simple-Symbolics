module SimpleSymbolics.Tests.CustomUnitCommandTests

open Expecto
open FSharp.Data.Adaptive
open SimpleSymbolics.MathLang.Eval
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

/// One statement through the REPL's path, printed. A syntax error prints its message.
let private run env source =
    match parseStatement env source with
    | Ok expr -> (evalLine env expr |> AVal.force).Result.PrettyPrint()
    | Error error -> error.Message

[<Tests>]
let tests =
    testList "Custom unit commands" [
        testCase "each statement prints its reply and its edge reply" <| fun _ ->
            let env = Env.Create()
            // Each row runs on the environment the rows above it left behind.
            let rows =
                [ "list units", "no custom units"
                  "undef units", "no custom units to remove"
                  "undef unit widgets", "widgets is not a custom unit"
                  "2 widgets", "2 widgets"
                  "3 gizmos", "3 gizmos"
                  "list units", "gizmos, widgets"
                  "undef unit widget", "widget is not a custom unit"
                  "undef unit widgets", "removed widgets"
                  "list units", "gizmos"
                  "5 widgets", "5 widgets"
                  "undef units", "removed 2 custom units"
                  "list units", "no custom units" ]
            for source, expected in rows do
                Expect.equal (run env source) expected source

        testCase "a reader created before the commands sees a removal and then a clear" <| fun _ ->
            let env = Env.Create()
            let isUnit = env.IsCustomUnit "widgets"
            Expect.isFalse (AVal.force isUnit) "not registered yet"
            run env "2 widgets" |> ignore
            Expect.isTrue (AVal.force isUnit) "registered by the first use"
            run env "undef unit widgets" |> ignore
            Expect.isFalse (AVal.force isUnit) "removed"
            run env "2 widgets" |> ignore
            Expect.isTrue (AVal.force isUnit) "registered again"
            run env "undef units" |> ignore
            Expect.isFalse (AVal.force isUnit) "cleared"

        testCase "a stored quantity keeps its unit after the unit is removed" <| fun _ ->
            let env = Env.Create()
            run env "a <- 2 widgets" |> ignore
            Expect.equal (run env "undef unit widgets") "removed widgets" "removal"
            Expect.equal (run env "a") "2 widgets" "the stored expression keeps its parsed unit"
            Expect.equal (run env "widgets") "widgets" "a later bare widgets is a variable"
    ]
