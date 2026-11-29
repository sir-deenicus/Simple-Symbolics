# Calculator dates, clock times and mod

A calculator user can type a date, a clock time, a date with a time, or a remainder directly, with no function call:

```
21:24 + 30 min                 21:54
9 am + 90 min                  10:30
12 pm                          12:00
9:00 - 21:24                   11 hr, 36 min
(21:24 - 20:24) : min          60 minute (Time)
2026-12-25 - today             26 days                  (on 2026-11-29)
tomorrow                       2026-11-30 (Monday)
tomorrow 9:00 - now            16 hr, 5 min             (at 16:55)
now + 90 min                   2026-11-29 18:25 (Sunday) (at 16:55)
oct 24, 5 pm                   2026-10-24 17:00 (Saturday)
2026-01-31 + 1 month           2026-02-28 (Saturday)
today + 1 month                2026-12-29 (Tuesday)
5 + 3 mod 4                    0
5 + (3 mod 4)                  8
(-3) mod 4                     1
gcd(5 + 3 mod 4, 6)            6
2026-02-30                     Error: invalid date 2026-02-30
2026 - 11 - 29                 1986
2026-11-29.5                   1985.5
```

## Commitments

- A date is written year-month-day with no spaces, four digits, two and two, such as 2026-11-29. The same digits with spaces around the hyphens remain a subtraction, and so does a form whose last number continues, such as 2026-11-29.5. A month outside 01-12 or a day past the end of its month is an invalid-date error, so a typo is reported instead of being read as a subtraction.
- A month name followed by a day is a date in the current year, such as oct 24 or October 24. The name is an English month name or its three-letter abbreviation, in any letter case. A month name with no day after it stays an ordinary name, so may and dec can still be variables.
- A clock time is written H:mm or HH:mm, with :ss optional, such as 21:24 or 9:05:30. An am or pm suffix makes it a 12-hour time, such as 12:23 am, which is 00:23. A whole number from 1 to 12 followed by am or pm is also a clock time, such as 12 pm for noon and 12 am for midnight. A whole number outside 1-12 before am or pm is an invalid-time error.
- A date, today or tomorrow followed by a clock time is a date and time. Separate the date and clock with a space or a comma, such as oct 24 5 pm or oct 24, 5 pm. Inside a function call, a comma separates arguments. Parenthesize a date and clock joined by a comma to pass one value, such as f((oct 24, 5 pm)).
- now is the current date and time. today and tomorrow are the current and next calendar dates. The three words are reserved: they cannot be assigned, defined as functions or read as custom units.
- The clock is read once per evaluation. Every now, today, tomorrow and month-name date in that evaluation agree, including those inside function calls. An adaptive result reads the clock again when a changed binding causes reevaluation. A function such as remaining(d) = d - today therefore gives the current answer each time it is called.
- An assignment stores its value with now, today and tomorrow replaced by their values on the assignment's line. start <- now therefore keeps the moment it was made. Other names in the assigned expression stay live, as they are today.
- Times are in the computer's local time zone.
- A whole number of months or years added to a date moves the calendar, such as 2026-01-31 + 1 month, which is 2026-02-28. The same holds through a variable: after span <- 1 month, today + span equals today + 1 month.
- A trailing mod n applies to the whole arithmetic expression before it on its side of an equation. 5 + 3 mod 4 means (5 + 3) mod 4. x = 5 + 3 mod 4 means x = 0. The result of mod lies from 0 up to n, also for a negative left side.
- A default date or clock time is supplied only when an operation needs a full timestamp. 21:24 + 30 min stays a clock time. 21:24 - now attaches the date of the line being evaluated to 21:24.

## Values

Three temporal value kinds join the calculator's existing numbers and quantities. Durations remain ordinary time quantities, such as 30 min or 3 days, so the existing unit vocabulary, conversion and printing apply to them unchanged.

| Kind | .NET type | Example | Printed as |
| --- | --- | --- | --- |
| Date | `DateOnly` | 2026-11-29, oct 24, today | `2026-11-29 (Sunday)` |
| Clock time | `TimeOnly` | 21:24, 12 pm | `21:24`, with `:ss` when the seconds are not zero |
| Date and time | `DateTimeOffset` with the local offset | 2026-11-29 21:24, now | `2026-11-29 21:24 (Sunday)`, with `:ss` when the seconds are not zero |

The weekday is printed because "which day is 2026-12-25" is a common question. Sub-second digits are not printed. The zone offset is not printed, because every value is local.

The AST holds what was written, not these values. A written date and time is held as its date and its clock time, and a month-name date as its month and day. Evaluation forms the values, because the offset needs the zone and the month-name year needs the clock.

## Grammar

The temporal literals are atoms. They are tried before numbers and names, so that 2026-11-29 and 21:24 are not read as a number followed by an operator or an output modifier.

| Form | Rule |
| --- | --- |
| Date | `dddd-dd-dd` with no spaces, not followed by a digit, `.`, `_` or a letter, so that 2026-11-29.5 and 2026-11-29e2 stay subtractions. A form that passes the boundary check is validated as a calendar date, and an impossible date is a parse error. |
| Month and day | One of the twelve English month names or their three-letter abbreviations, in any letter case, then whitespace, then a day of one or two digits, not followed by a digit, `.`, `_`, `:` or a letter. A day past the month's length in a leap year is a parse error, such as feb 30. feb 29 in a year that is not a leap year is an evaluation error, because the year comes from the clock. |
| Clock time | `H:mm`, `HH:mm`, optionally `:ss`, optionally whitespace then `am` or `pm`. Hours 0-23, or 1-12 with a suffix; minutes and seconds 00-59. Not followed by a digit or `.`. |
| Hour with suffix | A whole number, optional whitespace, then `am`, `pm`, `AM` or `PM`, not followed by a letter, digit or underscore. |
| Date and time | A date, a month and day, `today` or `tomorrow`, then whitespace or a comma with optional whitespace, then a clock time. In a function argument list, a comma separates arguments. A grouped expression within an argument can use the date and time comma. A trailing comma without a clock time is invalid outside a call. |
| Words | `now`, `today`, `tomorrow`, not followed by a letter, digit or underscore. |
| Remainder | An arithmetic expression, then whitespace, then the word `mod`, then whitespace or `(`, then a term: a number, variable, call or parenthesised expression. |

A clock literal does not collide with the `:` output modifier. The modifier is always followed by a unit name, `float` or `eng`, and never by a digit, so 21:24 fails to parse today. Mixed-case `Pm` stays petametre. A unit the user declares with `defunit:` wins over the clock reading, so after `defunit: pm` the input `3 pm` remains 3 of that unit. Picometres are written as picometre or picometres.

A month name is reserved only when a day follows it. A name followed by a number fails to parse today, because a call needs parentheses and a unit after a variable cannot start with a digit, so dec 5 displaces no existing reading.

A whole-number literal followed by a month or year unit name parses to a calendar-span leaf holding its count of months and the parsed quantity. Calendar arithmetic uses the month count. Ordinary quantity arithmetic uses the parsed coefficient and unit, preserving the original unit label in diagnostics.

`mod` becomes a keyword. A custom unit named mod can no longer follow a number, because `3 mod 4` would otherwise read as 3 of a unit called mod. The whitespace before `mod` is a separate requirement in the grammar, because the term parsers already consume trailing whitespace and would otherwise accept `3mod 4`.

The remainder form takes the place of plain arithmetic in an equation side, in an assignment body and in a function-call argument. Anything after `mod n` other than the end of the line, `=`, `)`, `,` or a `:` modifier is a parse error. 8 mod 3 + 1 is therefore rejected; (8 mod 3) + 1 and 8 mod (3 + 1) are accepted.

The words are their own AST case. The parser reads no clock and no zone.

## Arithmetic

Temporal values only take part in addition and subtraction. Any other operation on a temporal value is an error, such as multiplying a date.

| Left | Operator | Right | Result |
| --- | --- | --- | --- |
| Date | + or - | whole number of days | Date, moved by calendar days |
| Date | + or - | whole number of months or years, as a calendar span | Date, moved by calendar months |
| Date | + or - | other duration | Date and time, elapsed from the date's local midnight |
| Clock time | + or - | duration | Clock time, around the 24-hour clock |
| Date and time | + or - | whole number of months or years, as a calendar span | Date and time, the date moved by calendar months and the clock time kept |
| Date and time | + or - | other duration | Date and time, elapsed |
| duration | + | any temporal value | the same as temporal value + duration |
| Date | - | Date | Whole days, as the subtraction followed by `: days` prints |
| Clock time | - | Clock time | Duration from the right time forward to the left time on a 24-hour clock, from 0 up to 24 hours |
| Date and time | - | Date and time | Duration, negative when the left is earlier |
| Clock time | - | Date and time, either order | The line's date attached to the clock time, then date and time - date and time |
| Date | - | Date and time, either order | Local midnight attached to the date, then date and time - date and time |

A duration from a subtraction of two clock times or two dates and times prints as `: day hr min` prints it, leaving out zero parts. A result with every part zero prints as `0 min`. An output modifier on the line replaces that default, such as `(21:24 - 20:24) : min` or `(2026-12-25 - today) : weeks`.

A duration counts as whole days when its exact value in seconds is a whole multiple of 86400. 24 hr added to a date therefore moves it one calendar day. Added to a date and time, 24 hr is elapsed time, so across a daylight-saving change the clock time moves by an hour.

A calendar span is a quantity written as a whole-number literal and a month or year unit, such as `1 month` or `2 years`, in place or reached through a variable or function argument. A calendar move goes to the same day of the target month, and a day past the end of the target month becomes that month's last day, so 2026-01-31 + 1 month is 2026-02-28. A calendar span added on either side gives the same result, so 1 month + today equals today + 1 month. A calendar span in any other position has its fixed length, one twelfth of 365.2425 days per month. today + 2 months therefore moves the calendar, while today + (2 * 1 month) is an elapsed addition of 60.87375 days. Likewise today + 1 month + 2 days moves the calendar and then adds 2 days, while today + (1 month + 2 days) is an elapsed addition of 32.436875 days.

The remaining combinations are errors with a message naming both kinds, such as adding two dates, or subtracting a clock time from a date. A plain number added to a temporal value is an error that asks for a duration, such as 3 days, because a bare 3 has no unit.

## Local time

The zone is the calculator's zone, which is the computer's local zone by default. Every conversion between a local date and clock time and an instant happens in evaluation, against the zone in the evaluation scope.

- A written date and time takes the offset in force at its date and clock time. A written time in a daylight-saving gap is an invalid-time evaluation error, because that clock reading never occurs.
- A computed local time is resolved by the same rules, except that a gap is not an error. A calendar move, a local midnight attached to a date, and the line's date attached to a clock time are computed local times. One that lands in a gap moves forward by the length of the gap, such as 02:30 to 03:30.
- A local time in a repeated hour takes the earlier of its two instants, written or computed.
- Elapsed addition works on the instant. The result is converted back to the local zone before it is printed, so its offset can differ from the operand's.
- A result outside the range .NET supports, such as 9999-12-31 + 1 day, is an evaluation error, so a file run continues with the next line.

## Evaluation

The temporal rules live in the unit evaluator, `evalUnitExpr`. It already walks a line's arithmetic once, evaluating a variable's bound expression where the variable is used and a user function's body with its arguments substituted. Its result becomes one of four cases instead of a bare unit expression:

| Case | Produced by |
| --- | --- |
| Temporal value | A temporal literal, one of the three words, or temporal arithmetic that yields a date, clock time or date and time |
| Difference | A subtraction of two temporal values: its duration, and whether it prints as whole days or as day, hr and min |
| Calendar span | A calendar-span leaf: its count of months and evaluated quantity |
| Unit expression | Everything else, as today |

An `Add` or `Subtract` node dispatches on its operands' two results. A temporal value on either side follows the arithmetic table, where a difference counts as its duration and a calendar span as its months. Without a temporal value, both results become unit expressions and continue through the existing unit operators: a difference becomes its duration, and a calendar span its fixed length. Every other node, such as `Multiply`, a built-in call or an output modifier, takes unit expressions through one conversion function, which applies the same rule and reports a temporal value as an error naming the operation.

Because variables and calls are already evaluated in place, a temporal value or calendar span reaches the arithmetic through them unchanged. `end <- today` followed by `end + 1 day`, and `shift(t) = t + 30 min` followed by `shift(21:24)`, need no new lookup code. Each node is evaluated once, so the cost stays linear in the size of the expanded expression. `(21:24 - 20:24) : min` reaches the existing unit conversion as a duration, and `(2026-12-25 - today) / 7` divides a duration.

The pure evaluator gives no value for a temporal literal or word, so a line containing one falls through to the unit evaluator, as a line with a unit does today. The pure path is otherwise unchanged and keeps serving symbolic equations. At the top of a line, a temporal value prints through a new result case. A difference prints as its `: days` or `: day hr min` conversion would, through the existing conversion results.

`Modulo` is a case in both the pure and the unit evaluator. The unit evaluator accepts it only for dimensionless operands, so `(9 mod 5) m` is 4 m through the existing literal-times-unit path, and `(9 m) mod 5` is an error.

The clock reading and zone live in the evaluation scope, next to its variable and function lookups. Each evaluation takes one clock reading, including a reevaluation caused by a changed binding. A function call evaluates its body in the caller's scope and uses the same reading. Assignments capture their relative words at submission. The scalar output modifiers use their existing formatting messages when they receive a temporal value.

## mod

`a mod n` needs exact whole numbers with n at least 1. The result is a - n * floor(a / n), which lies from 0 up to n - 1. Any other operand is an error with the message "mod needs whole numbers and a positive modulus", including a symbol with no value, a float and a quantity with a unit.

## Errors

Parse errors are reported by the existing parser path, as `Error: ...`. The new parse errors are an impossible date or clock field, and text after `mod n`. Evaluation errors use the existing EvaluationError case. The new evaluation errors are a written time in a daylight-saving gap, feb 29 in a month-name date when the current year is not a leap year, an unsupported temporal combination, a result out of range, and an invalid mod operand.

## Placement

- `mathlang-parsers/Types.fs`: a `Temporal` literal case holding a date, a clock time, a written date and clock time, or a month and day; a case for the three words; a calendar-span leaf; a `Modulo` case in the AST; the clock reading and zone in the evaluation scope; a clock and zone in `Env`, defaulting to the system clock and the local zone, so that tests can fix both.
- `mathlang-parsers/Parser.fs`: the literal atoms, the month names, the words, the hour-with-suffix rule, the calendar-span leaf, the reserved words, and the remainder form.
- `mathlang-parsers/Eval.fs`: the unit evaluator's four-case result, its dispatch and conversion function; local-time resolution; a result case for temporal values and its printing; `Modulo`; the assignment step that replaces the three words before storing.

## Libraries

.NET `DateOnly`, `TimeOnly`, `DateTimeOffset`, `TimeZoneInfo` and `AddMonths` supply the calendar, month-end clamping and local-zone offsets. NodaTime was considered. NodaTime models calendar periods and zone resolution more exactly, but the rules above need only calendar steps, month-end clamping, the local offset and a gap check, which `TimeZoneInfo` provides through `IsInvalidTime`, `IsAmbiguousTime` and `GetAmbiguousTimeOffsets`, so a new dependency is not justified.

.NET `DateTime.Parse` was considered for month-name dates and rejected. With the invariant culture on .NET Framework 4.8, it reads Oct 24 5 pm as 2005-10-24 12:00 and 24 oct as 2024-10-01, and it rejects oct 24 5:30 pm. The month names are a fixed table of twelve names and their abbreviations, which the FParsec grammar matches directly, so the boundaries above stay in one parser. `mod` uses `BigInteger` division with a floor correction.

## Limits

- Zone offsets in input, such as +01:00, are left for later.
- A month-name date with a year, such as oct 24 2027, and a day before the month, such as 24 oct, are left out. A date in another year is written 2027-10-24. 24 oct already reads as 24 of the custom unit oct, because an unknown word after a number is a custom unit by design.
- yesterday is not included, because the settled words are now, today and tomorrow.
- mathlang-parsers/calc.fsx is a standalone copy of the parser for FSI and is not changed by this work.

## Tests

The risk areas are the grammar boundaries, evaluator integration, the clock lifetime, local-time resolution and the arithmetic table. Candidate checks, to be proposed at the merge point, with a fixed clock and zone:

- One parsing case per boundary: 2026-11-29 against 2026 - 11 - 29 and 2026-11-29.5, 21:24 against an output modifier, 12 pm against a declared pm unit, oct 24 5 pm, gcd(5 + 3 mod 4, 6), and 8 mod 3 + 1 rejected.
- Integration cases: a date reached through a variable, a clock time reached through a function argument, (21:24 - 20:24) : min, and 9:00 - 9:00 printing 0 min.
- Lifetime cases: start <- now keeping its moment on a later line, remaining(d) = d - today using the calling line's date, and a live result reading the clock again when a binding changes.
- One calendar case: span <- 1 month, then 2026-01-31 + span gives 2026-02-28.
- Local-time cases in a fixed zone: one elapsed addition across a daylight-saving change, and one gap case in which a written time is an error and the same clock time reached by a calendar move moves forward.
- An FsCheck property over random clock times and minute counts: (c + m min) - c equals m min reduced around 24 hours.
- An FsCheck property for mod against `BigInteger` arithmetic: the result r of a mod n satisfies 0 <= r < n and n divides a - r.
