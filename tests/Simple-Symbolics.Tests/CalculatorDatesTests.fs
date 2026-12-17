module SimpleSymbolics.Tests.CalculatorDatesTests

open System
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Numerics
open MathNet.Symbolics
open SimpleSymbolics.MathLang.Eval
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Types

let private fixedNow = DateTimeOffset(2026, 11, 29, 16, 55, 0, TimeSpan.Zero)
let private utcEnv () = Env.Create((fun () -> fixedNow), TimeZoneInfo.Utc)

let private parsed env source =
    match parse env source with
    | Ok expr -> expr
    | Error message -> failtestf "Could not parse %s: %s" source message

let private run env source = parsed env source |> eval env

let private outputs env rows =
    for source, expected in rows do
        Expect.equal ((run env source).PrettyPrint()) expected source

let private parseError env source expected =
    match parse env source with
    | Error message -> Expect.stringContains message expected source
    | Ok expr -> failtestf "Expected a parse error for %s, got %A" source expr

let private evaluationError env source expected =
    match run env source with
    | EvaluationError message -> Expect.stringContains message expected source
    | result -> failtestf "Expected an evaluation error for %s, got %A" source result

let private testZone =
    let atTwo = DateTime(1, 1, 1, 2, 0, 0)
    let start = TimeZoneInfo.TransitionTime.CreateFixedDateRule(atTwo, 3, 8)
    let finish = TimeZoneInfo.TransitionTime.CreateFixedDateRule(atTwo, 11, 1)
    let shift = TimeZoneInfo.AdjustmentRule.CreateAdjustmentRule(DateTime(2026, 1, 1), DateTime(2026, 12, 31), TimeSpan.FromHours 1., start, finish)
    TimeZoneInfo.CreateCustomTimeZone("Calculator tests", TimeSpan.Zero, "Test zone", "Standard", "Daylight", [| shift |])

let private moduloCases =
    gen {
        let! dividend = Gen.choose (-1000000, 1000000)
        let! modulus = Gen.choose (1, 10000)
        return bigint dividend, bigint modulus
    }

let private clockCases =
    gen {
        let! minute = Gen.choose (0, 1439)
        let! step = Gen.choose (-20000, 20000)
        return minute, step
    }

[<Tests>]
let tests =
    testList "Calculator dates and mod" [
        testCase "calendar and clock forms keep arithmetic and unit boundaries" <| fun _ ->
            let env = utcEnv ()
            outputs env [
                "2026-11-29", "2026-11-29 (Sunday)"
                "2026 - 11 - 29", "1986"
                "2026-11-29.5", "1985.5"
                "21:24", "21:24"
                "21:float", "21"
                "12 pm", "12:00"
                "oct 24 5 pm", "2026-10-24 17:00 (Saturday)"
                "oct 24, 5 pm", "2026-10-24 17:00 (Saturday)"
                "pickClock(dateArg, timeArg) = timeArg", "defined pickClock/2"
                "pickClock(oct 24, 5 pm)", "17:00"
                "keepDate(value) = value", "defined keepDate/1"
                "keepDate((oct 24, 5 pm))", "2026-10-24 17:00 (Saturday)"
                "defunit: pm", ""
                "12 pm", "12 pm"
            ]
            parseError env "2026-02-30" "invalid date"
            parseError env "oct 24, 2027" "Expecting"
            evaluationError env "feb 29" "invalid date"

        testCase "mod binds to one arithmetic side and works in arguments" <| fun _ ->
            let env = utcEnv ()
            outputs env [
                "x = 5 + 3 mod 4", "x = 0"
                "5 + (3 mod 4)", "8"
                "gcd(5 + 3 mod 4, 6)", "6"
            ]
            parseError env "8 mod 3 + 1" "Expecting"
            evaluationError env "5 mod 0" "positive modulus"

        testCase "temporal operands resolve through bindings and calls and convert as durations" <| fun _ ->
            let env = utcEnv ()
            outputs env [
                "end <- today", "2026-11-29 (Sunday)"
                "end + 1 day", "2026-11-30 (Monday)"
                "shift(t) = t + 30 min", "defined shift/1"
                "shift(21:24)", "21:54"
                "span <- 1 month", "1 months (Time)"
                "2026-01-31 + span", "2026-02-28 (Saturday)"
                "2026-12-25 - today", "26 days"
                "tomorrow - today", "1 day"
                "today - tomorrow", "-1 day"
                "9:00 - 9:00", "0 min"
                "(21:24 - 20:24) : min", "60 minute (Time)"
            ]
            evaluationError env "1 year + 1 kg" "year, kg"
            match run env "today - tomorrow" with
            | DateDifference(DateDifferenceDisplay.WholeDays count) ->
                Expect.equal count (Expression.FromInt32(-1)) "a date difference keeps its signed day count"
            | result -> failtestf "Expected a whole-day difference, got %A" result
            match run env "2026-11-28 08:58:30 - 2026-11-29 10:00" with
            | DateDifference(DateDifferenceDisplay.DayHourMinute(days, hours, minutes)) as result ->
                let minusOne = Expression.FromInt32(-1)
                let exactMinutes = Expression.FromRational(BigRational.FromInt(-3) / BigRational.FromInt 2)
                Expect.equal (days, hours, minutes) (minusOne, minusOne, exactMinutes) "elapsed counts keep their sign and exact remainder"
                Expect.equal (result.PrettyPrint()) "-1 day, 1 hr, 1.5 min" "one sign applies to the whole duration"
            | result -> failtestf "Expected a split elapsed difference, got %A" result

        testCase "assignments capture the clock and each evaluation reads it once" <| fun _ ->
            let mutable now = fixedNow
            let mutable reads = 0
            let env = Env.Create((fun () -> reads <- reads + 1; now), TimeZoneInfo.Utc)
            outputs env [
                "start <- now", "2026-11-29 16:55 (Sunday)"
                "remaining(d) = d - today", "defined remaining/1"
            ]
            run env "deadline <- 2026-12-25" |> ignore
            let remaining = parsed env "deadline - today" |> evalLive env
            Expect.equal ((AVal.force remaining).PrettyPrint()) "26 days" "initial live result"
            now <- now.AddDays 1.
            outputs env ["start", "2026-11-29 16:55 (Sunday)"]
            let beforeCall = reads
            outputs env ["remaining(2026-12-25)", "25 days"]
            Expect.equal (reads - beforeCall) 1 "one clock read for the submitted line and its call"
            run env "deadline <- 2026-12-27" |> ignore
            let beforeUpdate = reads
            Expect.equal ((AVal.force remaining).PrettyPrint()) "27 days" "the live result reads the new day"
            Expect.equal (reads - beforeUpdate) 1 "one clock read on reevaluation"

        testCase "elapsed shifts and civil month moves cross a clock gap by their own rules" <| fun _ ->
            let env = Env.Create((fun () -> fixedNow), testZone)
            outputs env [
                "2026-03-08 01:30 + 60 min", "2026-03-08 03:30 (Sunday)"
                "2026-02-08 02:30 + 1 month", "2026-03-08 03:30 (Sunday)"
            ]
            evaluationError env "2026-03-08 02:30" "invalid local time"

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "mod gives the unique nonnegative residue"
            (Prop.forAll (Arb.fromGen moduloCases) (fun (a, n) ->
                match run (utcEnv ()) $"({a}) mod {n}" with
                | PureExpression (Expression.Number value) when value.IsInteger ->
                    let residue = value.Numerator
                    0I <= residue && residue < n && (a - residue) % n = 0I
                | _ -> false))

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 100 }
            "clock shifts and forward differences agree across arbitrary wraps"
            (Prop.forAll (Arb.fromGen clockCases) (fun (minute, step) ->
                let clock = sprintf "%02d:%02d" (minute / 60) (minute % 60)
                let expected = (step % 1440 + 1440) % 1440
                match run (utcEnv ()) $"({clock} + {step} min) - {clock} : min" with
                | ForcedUnitExpression (Expression.Number value, _, _) ->
                    value = BigRational.FromInt expected
                | _ -> false))
    ]
