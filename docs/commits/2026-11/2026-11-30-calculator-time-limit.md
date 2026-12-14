# Bound calculator simplify, expand and factor by a time limit

Commit subject: feat(mathlang): bound calculator simplify, expand and factor by a time limit

A calculator user who asks for an expensive simplification now gets an answer within a time limit instead of waiting. A library caller can run any computation under a limit and learn whether the limit ran out.

## The problem

The calculator's simplify at the full and fuller levels, expand and factor run until they finish. Some inputs take seconds. For example, `simplify((a1+...+a8)*(b1+...+b8)*(c1+...+c8)*(d1+...+d8), full)` takes about 2 s and prints a sum of 4096 terms.

.NET 5 and later cannot stop a running thread. The expansion in MathNet.Symbolic.Ext checks no cancellation token. A computation that outlives a limit can therefore only be abandoned: the computation keeps one core busy until it returns, and its result is discarded.

## TimeLimit.run

The new module `TimeLimit` in Simple-Symbolics/TimeLimit.fs holds `type Bounded<'T> = Completed of 'T | TimedOut`. `TimeLimit.run limit f` runs `f` on the thread pool and waits up to `limit`. The result is `Completed (f ())` when `f` returns in time and `TimedOut` otherwise. An exception that `f` raises within the limit is rethrown with its original type and stack trace. An exception raised after the limit is read and discarded, so the exception never surfaces as an unobserved task exception.

The limit has a fixed range. `Timeout.InfiniteTimeSpan` calls `f` on the caller's thread. Any other limit of zero or less returns `TimedOut` without calling `f`. A positive limit above Int32.MaxValue milliseconds, about 24.8 days, raises ArgumentOutOfRangeException before `f` starts, because `Task.Wait` accepts no longer finite wait.

## TimeLimit.Lane

Each abandoned call keeps a core busy. The new `TimeLimit.Lane` runs at most one call at a time. A call abandoned after its limit occupies the lane until the call returns. `lane.TryRun(limit, f)` returns `None` without calling `f` while the lane is occupied, and otherwise returns `Some` of the outcome `run` gives. The lane is freed on every path, including the paths where `f` never runs.

## The calculator session

`Env.Create(clock, zone, limit)` is new and checks the limit's range when the session is created. `Env.Create(clock, zone)` and `Env.Create()` keep their shapes and use a 1 s limit. Each Env holds its limit and one Lane. Repeated timed-out lines in one session therefore leave at most one abandoned call.

## Fallback to the input

Simplify at the full and fuller levels, expand and factor now run in the session's lane under the session's limit. Each command first resolves names and builds its argument, and then only the library call runs in the lane. The Env caches name lookups in Dictionary objects without a lock, so an abandoned call must never read Env. On `TimedOut`, or when the lane is occupied, the command's value is the expression the command was asked to transform. That expression has the same value as the full result, so a nested use such as `simplify(p, full) + 1` keeps computing. A call with the wrong number of arguments, such as `expand(x, y)`, reports its arity error before the lane is tried. The example above now prints its input after 1 s with this note:

```
Note: simplify full reached the 1 s time limit and returned its input unchanged.
```

## One call per command and input

The calculator tries a line as a scalar expression first. When a unit operand appears, the calculator evaluates the whole line again as a unit expression. Each evaluation of a line now creates one memo, keyed by the command label and the input expressions, and both passes share the memo. `simplify(x*(x+y), full)*(1 kg)` therefore makes one bounded call and prints at most one note.

## Notes with each result

The new `evalLiveWithNotes` returns each evaluation's result together with the notes of the same evaluation. `evalLive` and `eval` keep their shapes. The REPL and the file runner print each note on its own line after the result. A note is not an error, so file mode does not count the line as failed.

The design is docs/time-limit-design.md, and the review record is docs/time-limit-reviews.md. Solve is left for a later step.

## Verification

The Release build of commandline-calc passed. Two new test lists passed. "Time limit" covers a lane freed when `f` never runs, the occupied lane, and an exception within the limit rethrown unwrapped. "Calculator time limit" covers the fallback with its note, one note across the scalar and unit passes, and the arity error under a zero limit. The tests fix each outcome with a zero limit, an infinite limit or a blocked worker, so no test depends on the speed of the machine. The existing "Calculator dates and mod" list passed with the new Scope field.
