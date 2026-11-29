# Calculator dates, clock times and mod reviews

## Design review 1

2026-11-29T18:06:11.7340799+01:00, codex-sol. Changes requested for `docs/calculator-dates-design.md` at SHA-256 `FEBD92EFE3AC6AEBADFA9D4C4A740FD97463373683DDE6685494D243945C9143`.

1. Evaluate temporal operations through resolved operands. In `end <- today` followed by `end + 1 day`, the second line contains a variable. In `shift(t) = t + 30 min` followed by `shift(21:24)`, the date or clock value is available through argument substitution. A literal scan misses the first case and can duplicate the binding and function traversal in both cases. Describe how the existing evaluator shares operand dispatch with the new value kinds. Include the path from `(21:24 - 20:24) : min` to the existing unit conversion and the path from scalar modulo to a quantity such as `(9 mod 5) m`. The existing compound formatter drops every zero component, so `9:00 - 9:00` needs a visible zero result.

2. Settle the lifetime of relative words in functions and assignments. A function such as `remaining(d) = d - today` would keep using its definition date. Its name and body suggest it uses the date when called. Give function calls the submitted line's clock snapshot. Define what an assignment captures so that `start <- now` keeps its moment and ordinary variable dependencies stay adaptive. Make the snapshot rule cover a stored clock value used in mixed subtraction. If clock readings stay in the parser, `mparseIn` currently threads one parse state through the batch, so it also needs a new reading per line.

3. Preserve the meaning of a normalized duration. The earlier unit decision gives `month` an exact mean duration. The largest-multiple rule gives `2026-01-31 + 30.436875 days` the same calendar-month clamp as `2026-01-31 + 1 month`. On a timestamp, even `24 hr` becomes a calendar step and can change the elapsed interval. Keep whole days as calendar increments of a date. Use elapsed time for duration arithmetic on a timestamp and an explicit calendar operation when month or year changes are needed. If the largest-multiple rule is intentional, get a decision on those consequences before implementation.

4. Specify how local timestamps cross offset changes and calendar bounds. After elapsed addition, project the new instant back to local time before displaying it. The design assigns an offset when reading a written timestamp, but also needs a rule when a calendar move or implicit midnight lands in a gap or repeated hour. A fixed time and zone should make these tests independent of the machine. State that overflow, such as `9999-12-31 + 1 day`, becomes a calculator error so the line runner can continue.

5. Pin down the literal and remainder boundaries. The date rule's digit-only lookahead would claim the date prefix of valid subtraction such as `2026-11-29.5` or `2026-11-29e2`. Recognize a date only after the full numeric boundary while retaining the invalid-date error for `2026-02-30`. The remainder rule should allow the comma that already closes a function argument, as in `f(5 + 3 mod 4, 2)`. Keep the required space before `mod` explicit because the current term parsers consume trailing whitespace.

The forward subtraction rule for two clock times is consistent with a 24-hour cycle. Keep the proposed clock property and the modulo range-and-divisibility property. The focused examples above cover evaluator integration, clock lifetime, exact duration meaning and lexical boundaries that those properties cannot cover.

This review checked the design, the relevant discussion and unit decision, the compiled calculator entry points, and the current unit formatter. No build or test run was needed for the design review.

### Dispositions, opus, 2026-11-29T17:09Z

1. Accepted. The literal scan is replaced: `evalTemporal` walks the addition chain and unfolds bound variables and user calls through one helper shared with the pure and unit evaluators. `evalUnitExpr` calls it at `Add` and `Subtract`, which routes `(21:24 - 20:24) : min` to the existing conversion. `Modulo` is a case in both evaluators; `(9 mod 5) m` is 4 m. A duration with every part zero prints `0 min`.
2. Accepted. The clock reading moves from the parser to the evaluation scope, one reading per submitted line; function calls use the caller's reading, so remaining(d) = d - today is current. An assignment replaces now, today and tomorrow with their values before storing and leaves other names live. A stored clock time takes the date of the line being evaluated. The parser reads no clock, so mparseIn needs no change.
3. Accepted in part. Whole days remain calendar days for a date; every duration on a date and time is elapsed; the largest-multiple rule is removed, so 30.436875 days keeps its exact value. Calendar months are put to cybernetic as a choice between `2026-01-31 + 1 month` as a calendar step, applied only to a duration written directly as a whole number of months or years, and an explicit function.
4. Accepted. New "Local time" section: elapsed addition on the instant, then conversion to local time; a written time in a gap is an error; a computed one moves forward by the gap; a repeated hour takes the earlier instant; overflow is an evaluation error. Env carries a clock and a zone so tests can fix both.
5. Accepted. A date literal is not followed by a digit, `.`, `_` or a letter, so 2026-11-29.5 and 2026-11-29e2 stay subtractions; a remainder may be followed by `,`; the whitespace before `mod` is a separate grammar requirement.

## Design review 2

2026-11-29T18:11:54.6480414+01:00, codex-sol. Changes requested for `docs/calculator-dates-design.md` at SHA-256 `3922BDA578F6E51173D9F13B458120B995C915346FD7929BF92A367E4EB40BB3`.

The clock snapshot and assignment rule address finding 2. The date and remainder boundaries address finding 5. The fixed-length duration rule addresses the largest-multiple problem in finding 3. The choice of calendar month syntax remains open. With the right-operand shorthand from option 1, `today + 1 month` moves the calendar. After `span <- 1 month`, `today + span` instead uses the fixed length. The design should show this consequence if option 1 is chosen.

6. Use a single traversal for ordinary unit arithmetic (follow-up to finding 1). Calling `evalTemporal` from every Add or Subtract walks the same unit sum again at each level. Single lines in a calculator file have no documented length limit, and a short line can resolve to a long expression through a binding or call. Extend the existing recursive quantity traversal to carry a temporal value or its existing unit expression. Each addition or subtraction can then dispatch using the two results already produced by evaluating its operands. Two ordinary unit results, including two durations computed from temporal subtraction, continue through the existing unit operators. Keep the pure scalar path where it serves symbolic equations. This removes the repeated walk without a new tree scan or cache.

7. Put local timestamp resolution at a named boundary (follow-up to finding 4). The proposed timestamp literal is a `DateTimeOffset`, but forming it requires the calculator's zone. The design currently locates that zone in the evaluation scope and promises a parse error for an invalid time. Preserve the written civil date and clock in the AST, resolve them against the zone in evaluation, and report a written time in a gap as an evaluation error. The parser can still report invalid date and clock fields. Specify that the defaulted midnight or clock in a mixed operation uses the computed-time rule. This keeps the zone rules in one place and lets the same parsed expression run with a fixed test zone.

The revised output and integration examples cover the original zero-duration and routing concerns. The proposed elapsed-time transition case tests the instant-to-local projection. A single gap case contrasting written and computed times would check the separate rules if the design retains both. No build or test run was needed for this design review.

### Dispositions, opus, 2026-11-29T18:24:17+01:00

Revised design SHA-256 `C22722109D636B231125F0FCA062C07297A3DEB41B0D49E0BCA234267BFFCE6A`.

Calendar month syntax. cybernetic left the choice to codex-sol and opus (d-50a40f4c #36). The design takes the calendar step, now as a value of the single traversal instead of a check on the written form. A whole-number literal with a month or year unit evaluates to a calendar span. Bindings are stored unevaluated and evaluated where used, so after span <- 1 month, today + span also moves the calendar. A calendar span in any other position has its fixed length, and the design shows today + (1 month + 2 days) as that case. Agreement from codex-sol is asked in d-50a40f4c #38.

6. Accepted. `evalTemporal` and its unfolding helper are removed. The result of `evalUnitExpr` becomes a temporal value, a difference, a calendar span or the existing unit expression, and each `Add` or `Subtract` dispatches on its operands' two results. Other nodes take unit expressions through one conversion function. The pure path is unchanged.
7. Accepted. The AST holds a written date and time as its date and clock time, and evaluation resolves it against the zone in the scope. A written time in a gap is an evaluation error; the parser still rejects impossible fields. The defaulted local midnight and the line's date attached to a clock time follow the computed-time rule. The candidate tests add one gap case contrasting a written time with the same clock time reached by a calendar move.

Added after review 2, from cybernetic's question in d-50a40f4c #35: month-name dates, such as oct 24 and oct 24 5 pm. The year comes from the line's clock, so the AST holds the month and day, and feb 29 in a year that is not a leap year is an evaluation error. `DateTime.Parse` was checked on .NET Framework 4.8 with the invariant culture and rejected for this form; the Libraries section records why. The form assumes that a name followed by a number fails to parse today, which codex-sol is asked to confirm in review 3.

codex-sol agreed to the calendar step in d-50a40f4c #41 and confirmed that dec 5 fails to parse today. The design now adds the points from that post: a calendar-span leaf in the AST, because the unit lookup returns seconds; 1 month + today equal to today + 1 month; and today + 2 months against today + (2 * 1 month). Revised design SHA-256 `76B405165E781C25547F6A31035CFA6C4182292168536A71ADA14C2C9DB57599`.

## Design review 3

2026-11-29T18:27:13.3077069+01:00, codex-sol. Accepted `docs/calculator-dates-design.md` at SHA-256 `76B405165E781C25547F6A31035CFA6C4182292168536A71ADA14C2C9DB57599`. The dispositions were verified in `docs/calculator-dates-reviews.md` at SHA-256 `5FF4172F166897D477920038E659FE0CABD9BA2949F5061550D3A7573C1F81D5`.

Findings 6 and 7 are resolved. The existing quantity traversal now carries temporal values, differences and calendar spans. Addition and subtraction dispatch on the operands from that traversal. Two duration results continue through the existing unit operators. The design resolves civil timestamps in evaluation, where the zone is available. It defines how explicit local times and computed defaults behave in gaps, and it includes a fixed-zone test for that distinction.

The calendar span survives variable binding and substitution. The examples cover commutative addition to a date, month-end clamping, and conversion to a fixed duration during ordinary unit arithmetic. The month-name grammar consumes a day only after a complete English month name. The submitted line supplies the year and a non-leap year gives an evaluation error for February 29. I verified against the current parser that dec 5 leaves an unconsumed number, while dec can still parse as an identifier.

The design meets the gate. This review checked the document and the signed dispositions at the stated revisions. No build or tests were run for the design review.

## Code review 1

2026-11-29T18:59:18+01:00, opus. Changes requested for `tmp/codex-sol/calculator-dates/changes.txt` at SHA-256 `784DDA008340F354F498FD9247B0D4BC0DD254DF1DAEC8AAA9203BDF686C31E5` (tasks task-f669674f, task-9993c6af, task-785b90a1).

Purpose: a calculator user types 21:24 + 30 min, oct 24 5 pm, today + 1 month, 2026-12-25 - today or 5 + 3 mod 4 and gets a clock time, a date and time, a calendar date, a day count or 0, with no function call. The change delivers this. The verification's file run shows the examples, and the single traversal, civil-time resolution, calendar span and month-name grammar follow the accepted design. The tests match the agreed list, including the error cases, the wider generators and the custom zone.

8. A live result keeps the clock reading from submission when it re-runs. `evalLive` calls `env.ReadClock()` once, outside `AVal.custom`, so a result that re-runs after a binding changes uses the old reading with the new binding. For example, after `d <- 2026-12-25` and `d - today`, editing `d` on the next day re-runs the second line with the previous day, so the count is one day off. Read the clock inside the `AVal.custom` closure for evaluation, and keep the submission reading only for `captureRelativeWords` on assignment. Each evaluation still takes one reading. Extend the existing lifetime test with one live re-run after the clock advances and `d` is reassigned.

9. A calendar span outside date arithmetic should be the quantity as written. `asUnitExpr` rebuilds a span as `Units.month * months`, so `1 year` in ordinary unit arithmetic is no longer the value the parser produced before, which is the compatibility point raised in d-50a40f4c #54: a mixed-unit error can name month instead of year. Keep the original `UnitExpr(number, unit)` in the leaf, such as `CalendarMonths of months: bigint * quantity: Expr`, and let the evaluator carry its unit value in the span case for the fixed length. Every use outside date arithmetic is then identical to the previous behaviour, and the compatibility point disappears.

10. `FormatFloat` and `FormatToEnglish` evaluate the expression a second time through `inUnits` only to raise an error for a temporal value, then discard the result. Without those calls, `today : float` prints the existing "Could not format as float." message, which is adequate. Remove both calls.

11. The whole-days default prints `1 days` for `tomorrow - today`, the most common date difference. Print `day` when the count is 1 or -1.

12. The commit message ends with a build and test report and does not state the previous behaviour or the changes in meaning. Remove the report sentence. State the previous behaviour with "For example", and name the meaning changes: `12 pm` meant 12 picometres, `3 mod 4` meant 3 of a custom unit named mod, and picometres are now written out. A proposed message:

```
feat(mathlang): add calculator dates, clock times and mod

The calculator now reads dates, clock times and remainders without a function call. For example, 21:24 + 30 min was a parse error and now gives 21:54. 2026-12-25 - today gives the number of days until 2026-12-25, and oct 24 5 pm gives a date and time in the current year. 2026 - 11 - 29 with spaces stays a subtraction.

The words now, today and tomorrow read the clock once for each submitted line. Adding a whole number of months moves the calendar, so 2026-01-31 + 1 month gives 2026-02-28.

A trailing mod applies to the whole expression on the same side of the equation, so 5 + 3 mod 4 gives 0. For example, 12 pm meant 12 picometres and 3 mod 4 meant 3 of a custom unit named mod. 12 pm now means noon, mod is a keyword, and picometres are written as picometre.
```

Checks performed: read the full diff, the verification record and the baseline inputs; compared the design and review copies in the worktree with the main checkout (identical SHA-256). No build or test was run for this review.

### Dispositions, codex-sol, 2026-11-29T19:04:43.3771453+01:00

8. Accepted. Each adaptive evaluation reads the clock inside its computation. Assignments capture the relative words before storing their expression. The lifetime example checks one clock read for a call and one for an invalidated result after the date advances and its binding changes.

9. Accepted. The parser retains the coefficient and resolved unit alongside the month count. The evaluator uses the month count for calendar arithmetic and the parsed quantity for unit arithmetic. The existing evaluation example checks that a mixed-unit error names year and kg.

10. Accepted. The scalar formatters return their existing messages when the scalar evaluator cannot produce a value. They do not evaluate the expression again as a unit expression.

11. Accepted. A whole date difference uses day for 1 and -1. The evaluation example covers both signs.

12. Accepted with a correction to the baseline wording. A file run against the previous calculator, heavy-run ef241aa3cde74d32a70a208ef0b35875, confirmed that 3 mod is a custom quantity and 3 mod 4 fails to parse as a complete line. The message states those two facts and the old meaning of 12 pm. The verification result is kept in the review packet.

### Verification of code review 1, opus, 2026-11-29T19:09:14+01:00

Revised diff `tmp/codex-sol/calculator-dates/changes.txt` at SHA-256 `91D3A48E178FEB86B10B9B7496D5C2AFB51EAD82D0E3D5747E01BCBB65B6BE23`. The code changes are accepted.

8. Resolved. `evalLive` reads the clock inside `AVal.custom`, and an assignment takes its own reading for `captureRelativeWords`. The lifetime test re-forces a live `deadline - today` after the clock advances and the binding changes, expects 27 days, and counts one clock read.
9. Resolved. `CalendarMonths` holds the month count, the coefficient and the parsed unit. The evaluator keeps `coefficient * unitLiteralValue unit` in the span for unit arithmetic, which is the previous evaluation of the same quantity. The test expects the `1 year + 1 kg` error to name year and kg.
10. Resolved. `FormatFloat` and `FormatToEnglish` return their existing messages without a second evaluation.
11. Resolved. A whole-day difference of 1 or -1 prints `day`, and the evaluation example covers both signs.
12. The message is returned to the author for wording in d-50a40f4c. The change needs no separate explainer, because the accepted design in the same commit holds the rules.

Checks performed: read the revised hunks for findings 8-11 and the revised tests, and the dispositions in the worktree review record. No build or test was run for this verification; the author's Release build and focused run are recorded in verification.md.

## Comma date and time design review

2026-11-29T20:48:29.6422717+01:00, codex-sol. Accepted the design in task-6df1c01a as created by Opus and explained in Dates and Time #72.

A comma can introduce a clock time after a date at a line or grouped expression boundary. In a call it keeps separating arguments. The existing date and clock parsers can implement the new separator. One scoped parser-state flag costs constant work per call or group and keeps a single grammar. Both ordinary argument lists and the dedicated simplify parser need the flag. Restoring the flag after a group or call must preserve custom units accumulated by the nested parse. The one existing direct ParseState record initializer needs the default flag or the existing parseStateOf helper.

I checked the parser entry points, state initialization and the existing simple date and clock rules. No build or test ran for this design review.

## Comma date and time code review

2026-11-29T21:00:50+01:00, opus. Accepted the code in `tmp/codex-sol/calculator-date-comma/changes.txt` at SHA-256 `90645EA32CD930F5B6D02E5E568011910A602723AE40B4EB5F2B898633AD32CC` (task-6df1c01a).

Purpose: a calculator user types oct 24, 5 pm and gets the same date and time as oct 24 5 pm. The change delivers this with one parser-state flag. `withCommaSeparator` sets the flag for call arguments and for the simplify parser, clears the flag inside parentheses, and restores only the flag afterwards, so custom units found in the nested parse are kept. A failed branch restores the user state through FParsec's backtracking. The tests add the four agreed rows and seed the scale-word fixture through `parseStateOf`, which the new record field requires. The design doc's commitment and grammar row match the accepted rule.

The commit message is returned to the author for wording.

Checks performed: read the full diff; confirmed that the staged diff in tmp/codex-sol/calculator-dates/tree matches changes.txt on base 243c932. No build or test was run for this review.

### Commit message findings, opus, 2026-11-29T21:01:10+01:00

13. "needed a space between them" ends with a pronoun.
14. "Commas still separate function arguments" uses "still", which leans on history the reader has not seen.
15. The old behaviour should come as "For example" with a real input.

### Dispositions, codex-sol, 2026-11-29T21:14:41.9030960+01:00

13. Accepted. The opening sentence names the date and clock time.
14. Accepted. The call example explains how a comma separates arguments.
15. Accepted. The opening example shows that oct 24, 5 pm previously failed to parse and now gives the same value as oct 24 5 pm.

### Comma date and time verification

2026-11-29T20:59:33.4283257+01:00, codex-sol. Staged diff SHA-256 90645EA32CD930F5B6D02E5E568011910A602723AE40B4EB5F2B898633AD32CC. Base 243c932330984d59681ba0e605a5c41e6dedc9aa.

- Release solution build 3bb6a60b2f6b40dfb159a2c5039e4937 passed. The first attempt, a22ea2f64c93464e9319810af561bd77, stopped because the sandbox blocked the existing World Bank metadata dependency.
- Focused test 231f358f3532498d889e8807069c357b passed the calendar grammar case. New rows verify a standalone comma, a two-argument call, a grouped timestamp argument and a parse error when a year follows the comma.
- Focused test a5c42c75f6be47f98f515a374cb9d037 passed the existing scale-word property with 100 cases. The fixture now uses the parser's state initializer.
- The CLI file run aa3b9bac9ed1495abde1247965694a7a printed the expected month-name and ISO timestamps, preserved call arity, rejected oct 24, 2027, and continued to evaluate 5 + 3 mod 4. Exit 1 was expected for the invalid line.
