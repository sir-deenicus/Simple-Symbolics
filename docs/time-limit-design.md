# Time-bounded computation

A calculator user who asks for an expensive simplification gets an answer within a time limit instead of waiting. A library caller can run any computation under a limit and learn whether the limit ran out.

## Usage

In the calculator, with the default limit of 1 s:

```
simplify((a1+a2+a3+a4+a5+a6+a7+a8)*(b1+b2+b3+b4+b5+b6+b7+b8)*(c1+c2+c3+c4+c5+c6+c7+c8)*(d1+d2+d3+d4+d5+d6+d7+d8), full)
Out[1]: (a1 + a2 + ... + a8)*(b1 + ... + b8)*(c1 + ... + c8)*(d1 + ... + d8)
Note: simplify full reached the 1 s time limit and returned its input unchanged.
```

Without a limit, the same line takes about 2 s and prints a sum of 4096 terms.

The abandoned call from line 1 runs for about one more second. A bounded command typed during that second returns its input at once:

```
expand((x+1)^2)
Out[2]: (x + 1)^2
Note: expand returned its input unchanged because an earlier time-limited call has not finished.
```

In F#:

```fsharp
match TimeLimit.run (TimeSpan.FromSeconds 1.) (fun () -> fullSimplify e) with
| Completed r -> r
| TimedOut -> e
```

## Commitments

1. `TimeLimit.run limit f` returns `Completed (f ())` when `f` returns within `limit`, and `TimedOut` when the limit runs out first. An exception that `f` raises within the limit is rethrown as raised, not wrapped in an AggregateException.
2. The limit has a fixed range. `Timeout.InfiniteTimeSpan` calls `f` on the caller's thread and returns `Completed`. Any other limit of zero or less returns `TimedOut` without calling `f`. A positive limit above Int32.MaxValue milliseconds, about 24.8 days, raises ArgumentOutOfRangeException before `f` starts, because `Task.Wait(TimeSpan)` accepts no longer finite wait. Tests use the zero and infinite limits to fix the outcome, so no test depends on the speed of the machine.
3. On `TimedOut`, the worker's result and any late exception are discarded. The worker can keep running on a thread-pool thread until it returns or raises. A finite `Lane.TryRunCancellable(limit, f)` passes a cancellation token to `f` and requests cancellation once `Task.Wait` reports that the limit ran out. The caller returns without waiting for the worker or its cancellation callbacks. The token source stays alive until both settle. A zero limit skips the worker and an infinite limit calls it inline with `CancellationToken.None`.
4. A `TimeLimit.Lane` runs at most one call at a time, and a call abandoned after its limit occupies the lane until `f` returns. `lane.TryRun(limit, f)` returns `None` without calling `f` while the lane is occupied. Otherwise `TryRun` returns `Some` of the outcome that `run` gives. The lane is freed on every path: `f` returned, `f` raised, or `f` was never called because the limit was zero or less. `TryRun` checks the limit's range before taking the lane. An out-of-range limit raises ArgumentOutOfRangeException whether or not the lane is occupied, and the lane stays as it was. Therefore repeated timed-out lines in one calculator session leave at most one abandoned call, instead of one per line.
5. The wrapped function is a pure library call on an expression whose names are already resolved. The calculator's Env caches name lookups in Dictionary objects without a lock (mathlang-parsers/Types.fs:143-151), and its results are adaptive values. An abandoned call that read Env could corrupt those Dictionary objects or hold an adaptive lock. The command therefore reads Env and builds its argument first, then wraps only the library call.
6. The calculator's simplify at the Mid and High levels, expand and factor run in the session's lane under the session's limit. An explicit expand uses `Algebraic.expandWithCancellation` from MathNet.Symbolic.Ext 0.49.83. Simplify and factor ignore the token and may continue after the limit. Sum and integrate also run in the lane: a sum's body expansion, closed forms and written-out terms, and an integral's integrator. The sum's body expansion takes the token, and the rest of sum and integrate ignore it. On `TimedOut`, or when the lane is occupied, the command's value is its fallback. The fallback of simplify, expand and factor is the expression the command was asked to transform. The fallback of sum and integrate is the held sum or integral, so a timed-out `sum(1, 10, k -> k^2)` prints the sum unevaluated. Each fallback has the same value as the full result. A nested use keeps computing with that value, such as `simplify(p, full) + 1`. The line prints one note per distinct command and input after its result. Each note is a `TimeLimitNote` value: `ReachedLimit(command, limit)` when the limit ran out, including a zero limit that never starts the command, and `LaneOccupied command` when an earlier time-limited call still occupied the lane. `LineOutcome.TimeLimitNotes` holds the notes, and the `LineOutcome.Notes` member renders them as the printed sentences. A note is not an error, so file mode does not count the line as failed.
7. One evaluation of a line runs each distinct command and input at most once. The calculator tries a line as a scalar expression first. When a unit operand appears, the calculator evaluates the whole line again as a unit expression (mathlang-parsers/Eval.fs:777-783). Both passes share one memo, so `simplify(x*(x+y), full)*(1 kg)` makes one bounded call and prints at most one note.
8. A finite limit is the duration passed to `Task.Wait` after the library call is queued on the thread pool. Parsing, operand resolution and formatting add their own time. A line with several commands that each finish just under the limit waits for each in turn.
9. solve is left for a later step. Its results already carry an Unresolved channel (mathlang-parsers/Eval.fs:298-305), and a timed-out solve fits there as a new reason.
10. Library functions such as fullSimplify and Algebraic.expand take no limit. A library caller composes them and chooses its own limit with `TimeLimit.run` or a `Lane`. `Algebraic.expandWithCancellation` accepts a token and can be composed with `Lane.TryRunCancellable`.

## Placement

- `Simple-Symbolics/TimeLimit.fs`, compiled before Core.fs, holds `type Bounded<'T> = Completed of 'T | TimedOut`, `TimeLimit.run` and `TimeLimit.Lane`. All entry points share one private wait function. A positive limit runs `f` with `Task.Run` and waits with `Task.Wait(TimeSpan)`. An exception within the limit is rethrown through `ExceptionDispatchInfo`, so the original exception keeps its stack trace. Both lane methods take the lane with `Interlocked.CompareExchange` and free it when the worker settles. After a timeout, either a fault continuation reads the worker's exception or the cancellable path calls `CancelAsync`. The latter observes late faults and disposes the token source after the worker and cancellation tasks have both finished.
- `Env.Create(clock, zone)` and `Env.Create()` keep their shapes and use a 1 s limit. A new overload `Env.Create(clock, zone, limit)` takes the limit and checks its range as commitment 2 states, so a bad limit fails when the session is created. Env holds the limit and one Lane, both private.
- scopeOf (mathlang-parsers/Eval.fs:787-792) runs once for each adaptive evaluation of a line. scopeOf creates a per-evaluation context holding the memo and the notes. The memo is a Dictionary keyed by the command label and the input expressions, such as `("simplify full", [x*(x+y)])`. Scope has one field for bounded evaluation, `Bounded : string -> Expression list -> Expression -> (CancellationToken -> Expression) -> Expression`. Its arguments are the command label, the input expressions, the fallback and the computation, which takes a cancellation token. `Bounded` returns the memo entry when one exists. Otherwise `Bounded` runs the computation in the session lane. On `TimedOut`, `Bounded` records `ReachedLimit` with the command label and the session's limit. On an occupied lane, `Bounded` records `LaneOccupied` with the command label. In both cases `Bounded` takes the fallback as the value. `Bounded` then stores the value in the memo and returns the value. The memo and the notes change only on the evaluating thread, after `TryRun` returns, so an abandoned call never touches them. Adding the field changes the construction of Scope, which happens only in scopeOf, as the Now and Zone fields did in commit 243c932. The symbolic-variable evaluation at Eval.fs:684-686 copies the scope with `{ scope with Var = ... }`, so the copy keeps the same `Bounded` function without extra code.
- The simplify sites call `scope.Bounded` around the library call. The expand and factor sites go through `applyBuiltinIn` in Eval.fs. The helper calls `validateBuiltinArity` first, before the memo and the lane, so a malformed call such as `expand(x, y)` reports its arity error under any limit. The helper looks up the bounded builtin case-insensitively and passes its canonical name and computation to the scope. The expand entry passes the token to the library. The factor entry and the simplify sites ignore it. The helper calls `applyBuiltin` directly for other builtins. The simplify sites and the helper pass the expression the command transforms as the fallback. The sum and integrate sites in Eval.fs pass the held sum or integral as both the only input and the fallback.
- `evalLiveWithNotes : Env -> Expr -> aval<ExpressionChoice * string list>` returns each evaluation's result with the printed notes of the same evaluation, projected from the `Result` field and the `Notes` member of evalLine's LineOutcome. A caller that branches on the kind of note, such as a notebook that stops a cell when the lane is occupied, reads `TimeLimitNotes` from evalLine instead. evalLive maps evalLiveWithNotes to the result, and eval forces evalLive. evalExpr and evalStatement keep their parameters. A re-force that reuses the cached outcome returns the same notes. A re-evaluation creates a new context, so notes from an older evaluation never repeat and the new result's notes are never lost. The REPL and the file runner (commandline-calc/Program.fs) read `Notes` from evalLine and print each note on its own line after the result.

## Cost

Each wrapped command with a positive finite limit costs one thread-pool hop and one wait. A cancellable call also allocates a token source. Each evaluation of a line allocates one empty Dictionary and one notes list.

## Libraries considered

- `Task.Wait(TimeSpan)` in .NET supplies the whole timeout mechanism and is used.
- `SemaphoreSlim(1, 1)` with `Wait(0)` would also serve as the lane's flag. SemaphoreSlim is disposable and supports waiting, which the lane never does, so one interlocked flag is simpler.
- `Async.RunSynchronously` with a timeout cancels only at Async binds, so a synchronous library call is abandoned in the same way. The Async wrapper adds nothing.
- Polly's pessimistic timeout also abandons the delegate, and Polly's bulkhead limits concurrent calls. The dependency would replace about 40 lines.
- A child process can be killed, which stops the work. Expressions would have to be serialised both ways, and process start-up costs about 100 ms per call. That cost is out of proportion for a calculator command.
- FSharp.Data.Adaptive has no timeout.

## Limits

- While an abandoned call runs, every bounded command in the session returns its fallback with the occupied-lane note, even a quick command. The refusals buy a bound of one abandoned call per session. Commands outside the lane, such as simplify at the Low level, are unaffected.
- A library caller who uses `run` without a lane can still accumulate abandoned calls.
- A wall-clock limit lets the same input finish on an idle machine and time out on a loaded one. Commitment 2 keeps tests independent of this.
- A cancellable call releases the lane when its worker observes cancellation and settles. The occupied-lane rule still applies in the interval after the caller returns.
- Two calls can run at once, the abandoned one and the current line's unbounded work. Ext's opus confirmed that Algebraic.expand, Rational.simplify, the Polynomial functions and Structure read and write no module-level mutable state and take no lock in 0.49.77 and 0.49.78. The only shared state in Ext is the formatter's name-style and operator tables, which the calculator never changes and the wrapped calls never format. Simple-Symbolics writes its module-level settings only through setInfix and setLatex, which the calculator never calls.

## Verification at the merge point

Proposed tests, each with the defect it catches:

1. Fallback and note channel. With a fixed clock and a zero limit, `simplify(x*(x+y), full)` gives `x*(x+y)` and one note. With an infinite limit, the same line gives `x^2 + x*y` and no note. The calculator resolves `x + x` to `2*x` before simplify runs, so that input could not tell the two outcomes apart. The test catches a broken fallback, a lost note or a limit that never reaches the command.
2. One call per occurrence. With a zero limit, `simplify(x*(x+y), full)*(1 kg)` gives exactly one note. The test catches a second call or a second note from the unit pass.
3. Lane freed when `f` is never called. On one lane, `TryRun` with a zero limit gives `Some TimedOut`. A `TryRun` with a limit above Int32.MaxValue milliseconds raises ArgumentOutOfRangeException. A following `TryRun` with the infinite limit gives `Some (Completed _)`. The test catches a lane left occupied on the two paths where `f` never runs.
4. Occupied lane. `f` blocks on a ManualResetEventSlim. `TryRun` with a 1 ms limit gives `Some TimedOut`, and a second `TryRun` gives `None` without calling its `f`. The test then sets the event. The outcome is fixed because `f` cannot return before the event is set. The test catches a missing admission rule.
5. Exception within the limit. `f` raises an InvalidOperationException at once under a 1 min limit, and `run` rethrows InvalidOperationException. The test catches an AggregateException wrapper.
6. Arity before the lane. With a zero limit, `expand(x, y)` gives the arity error that it gives today. The test catches a fallback that turns a malformed call into a successful result.
7. Cancellation after the deadline. A controlled worker waits for its token to be signalled and reports whether it received the signal. The test catches a deadline that returns `TimedOut` without signalling the worker. The existing trace cases exercise expand falling back under a zero limit and returning the expanded value under an infinite limit.

A late fault after a timeout surfaces only at garbage collection, so commitment 3's discarding of late faults has no test.
