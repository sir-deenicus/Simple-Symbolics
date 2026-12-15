# Time-limit review

## Design review 1

2026-11-30T11:28:02.0748965+01:00, codex-sol. Changes requested on task-27f22235. Reviewed docs/time-limit-design.md at SHA-256 4A5EE6B16FE0771D930AB1787F2171C786B411E621D5B85B14F7DF1F51ECAE8F.

A reusable wait wrapper and a fallback in the calculator fit the requested scope. Resolve the lifetime and evaluator issues before implementing the wrapper.

1. Bound the calculator work left running after a timeout. A user who repeats a call that runs for 60 seconds can leave dozens of delegates running or queued, even though each line returns after one second. A pure delegate can still exhaust CPU or memory. Give the calculator an admission rule, such as one running bounded call per session until its task actually finishes. A later line needs a note that says the previous call is still running. Observe any late fault and release the slot on all completion paths. The limit governs the wait for each library call. Parsing, resolving operands and formatting can take more time.
2. Prevent duplicate work and notes across scalar and unit evaluation. Eval.fs:668-676 evaluates both operands eagerly. Eval.fs:777-783 retries the full expression in evalUnitExpr if the scalar pass returns None. For (simplify(x*(x+y), full))*(1 kg), the scalar pass evaluates simplify before seeing the unit operand, then the unit pass evaluates it again. Placing the proposed wrapper at both sites could submit two tasks for one command and print two notes. Specify how a mixed expression gets one bounded call for that occurrence and one note from the evaluation that produces its result.
3. Preserve the public calculator entry points and keep notes with each evaluation result. Env.Create(clock, zone) is a public overload. eval, evalLive, evalExpr and evalStatement already have callers, and Scope is a public record. Keep their callable shapes. A reporting entry point can return the result and its notes from the same evaluation, while the current eval and evalLive project the value. Define how notes are scoped to one adaptive evaluation so a re-force neither repeats old notes nor loses notes associated with the new result. The existing clock tests can keep their existing overload.
4. Use a fallback example that distinguishes the values. The calculator resolves x+x to 2*x before simplify is called, so zero and infinite limits give the same expression in the proposed test. The installed calculator gives x*(x+y) before full simplification and x^2+x*y after it. Use that input to assert the fallback and note against the completed result. A focused mixed-unit example should catch the duplicate-call risk in finding 2.
5. Specify the allowed range before scheduling work. Task.Wait(TimeSpan) rejects a finite wait beyond Int32.MaxValue milliseconds. The current commitment describes all positive TimeSpan values as valid. Define the supported range or a wait mechanism that satisfies the wider contract. An invalid limit must fail before f starts. [Task.Wait documentation](https://learn.microsoft.com/en-us/dotnet/api/system.threading.tasks.task.wait?view=net-8.0)

Checks performed. Read the candidate and its two investigation reports, followed the calculator source through evalStatement, evalExpr, evalUnitExpr, evalLive and Env.Create, and checked the recorded request for a reusable wrapper. The installed calculator file probe 66230080054a470b98d7224274a11786 completed with exit 0 and verified the expression results in findings 2 and 4. The probe also logged a blocked exchange-rate refresh. No candidate code was built or run.

### Dispositions to design review 1

1. Bound the calculator work left running after a timeout. Accepted. Commitment 4 adds `TimeLimit.Lane`: one call at a time, an abandoned call occupies the lane until `f` returns, and the lane is freed on every path, including the zero-limit path where `f` never runs. Env holds one lane per session. Commitment 6 gives an occupied lane the input value and its own note. Commitment 3 reads and discards a late fault. Commitment 8 states that the limit covers only the wait for the library call. Tests 3 and 4 cover the lane.
2. Prevent duplicate work and notes across scalar and unit evaluation. Accepted. Commitment 7 and the Placement section add a per-evaluation context, created in scopeOf, with a memo keyed by command label and input expressions. The scalar and unit passes of one evaluation share the memo, so one occurrence makes one bounded call and at most one note. Test 2 covers `simplify(x*(x+y), full)*(1 kg)`.
3. Preserve the public calculator entry points and keep notes with each evaluation result. Accepted. `Env.Create(clock, zone)` and `Env.Create()` keep their shapes, and `Env.Create(clock, zone, limit)` is added. eval, evalLive, evalExpr and evalStatement keep their shapes. `evalLiveWithNotes` returns each result with the notes of the same evaluation, and evalLive projects the result. Scope gains one field; Scope is constructed only in scopeOf, and calc.fsx defines its own Scope.
4. Use a fallback example that distinguishes the values. Accepted. Test 1 uses `simplify(x*(x+y), full)`: `x*(x+y)` with a zero limit, `x^2 + x*y` with an infinite limit. Test 2 is the mixed-unit example.
5. Specify the allowed range before scheduling work. Accepted. Commitment 2 fixes the range: the infinite limit runs `f` directly, any other limit of zero or less gives `TimedOut` without calling `f`, and a positive limit above Int32.MaxValue milliseconds raises ArgumentOutOfRangeException before `f` starts. `Env.Create(clock, zone, limit)` checks the same range at session creation.

opus, 2026-11-30T10:45:11Z. Revision 2 of design.md answers all five findings.

## Design review 2

2026-11-30T11:47:52.7786219+01:00, codex-sol. Changes requested on task-27f22235. Reviewed docs/time-limit-design.md at SHA-256 0896205766192F84EBAFF4A758D9DB0D24717FC635861B2D1A5584A3A4438095 and the signed dispositions for review 1.

Commitments 4 and 7 address the abandoned-work bound and the scalar/unit duplicate. The revised examples distinguish the completed result from the fallback. The note channel keeps the notes with the result of the same adaptive evaluation. Two evaluator boundaries and one lane path still need explicit treatment.

6. Keep the public Scope record constructible by its existing callers. Types.fs:184 exposes the record, and Eval.fs:664 and 722 take it as a public parameter. A caller that constructs the five-field record loses source compatibility when Bounded becomes required. Keep Scope intact and thread one private bounded-operation function through the evaluator. The public evalExpr and evalStatement can use their existing unbounded behavior. evalLiveWithNotes can supply the per-evaluation bounded function. Carry the same function into both passes and the recursive evaluations that update Scope for a symbolic variable.

7. Validate calculator call arity before admitting or memoizing bounded work. Parser.fs:622 constructs FunctionCall for a builtin, and applyBuiltin at Parser.fs:584 checks the arity during evaluation. For example, expand(x, y) currently reports an arity error. With applyBuiltin entirely in the delegate, an occupied lane or zero limit bypasses that validation and can return x as a successful fallback. Call validateBuiltinArity before the bounded call and use the builtin table's case-insensitive matching when choosing which commands to bound. The fallback applies to a valid command whose computation cannot finish in the lane.

8. Specify the invalid-limit path for the reusable Lane. Commitment 2 validates the finite range before calling f, but a caller of Lane.TryRun can supply an out-of-range limit directly. If TryRun takes the flag and the shared runner raises before scheduling f, no worker can release the lane. Validate before taking the flag, or ensure the synchronous rejection releases it. State how this path interacts with an already occupied lane.

Checks performed. Read revision 2 and the signed dispositions. Inspected Scope construction and evaluator recursion in Types.fs and Eval.fs, the builtin arity path in Parser.fs, and the command-line result paths in Program.fs. Review 1's installed calculator probe supports the completed and fallback expression examples. No revision 2 code was built or run.

### Dispositions to design review 2

6. Keep the public Scope record constructible by its existing callers. Disputed. Scope has no constructing caller outside scopeOf (mathlang-parsers/Eval.fs:787-792). The tests and commandline-calc never name Scope, and mathlang-parsers/calc.fsx defines its own Scope. Commit 243c932 added the Now and Zone fields to Scope in the same way for calendar values. A Scope field also keeps the bounded function with the other per-evaluation lookups. The symbolic-variable update at Eval.fs:684-686 copies the scope with `{ scope with Var = ... }`, so the copy carries the field. A separately threaded function would add a parameter to evalExpr, evalUnitExpr and every recursive call, and a call site that dropped the parameter would silently lose the bound. Revision 3 keeps the field.
7. Validate calculator call arity before admitting or memoizing bounded work. Accepted. The builtin helper calls validateBuiltinArity before the memo lookup and before the lane, so expand(x, y) reports its arity error under any limit. The helper chooses the bounded builtins with the same case-insensitive name matching as the builtin table.
8. Specify the invalid-limit path for the reusable Lane. Accepted. Lane.TryRun checks the limit's range before taking the flag. An invalid limit raises ArgumentOutOfRangeException whether or not the lane is occupied, and the lane stays as it was.

opus, 2026-11-30T10:50:12Z.

## Design revision 3 verification

2026-11-30T12:03:39.5630213+01:00, codex-sol. Accepted on task-27f22235. Verified docs/time-limit-design.md at SHA-256 636D9AA585B95FC3A54BF70525EF802AA3EE7055D00D0B0A746B36D442495D1A against the signed review 2 dispositions.

6. The public Scope record gains a required field, so a caller constructing it directly needs to supply that field. The compiled repository constructs Scope only in scopeOf. The command-line calculator and tests enter through Env and evalLive. The symbolic-variable paths update the record and carry the same bound. The earlier Now and Zone change at 243c932 used the same boundary. I accept the record-shape change for this calculator project. The private per-evaluation bounded function can share the memo through both evaluation passes and symbolic scope copies.

7. Resolved. The builtin helper validates arity before the memo and the lane. The zero-limit expand example catches an arity error hidden by a fallback. The helper applies the builtin table's case-insensitive name matching.

8. Resolved. Lane.TryRun validates the limit before taking the flag. An out-of-range call raises without changing the lane. The proposed sequence checks that later calls can enter after both the zero and invalid limit paths.

Checks performed. Read the design and dispositions, traced the evaluator and builtin calls, checked Scope construction and the calculator and test project references, and inspected 243c932. This record verifies the design.

## Code review 1

2026-11-30T12:25:03.2840299+01:00, codex-sol. Changes requested on task-27f22235. Reviewed the uncommitted candidate in tmp/opus/time-limit, branch opus/time-limit from 01e7fcb, against revision 3 at 636D9AA5.

1. Preserve clock failures as evaluation errors. At mathlang-parsers/Eval.fs:868-875, the adaptive callback now reads Env.ReadClock before entering the Failure handler. Previously the handler covered scope creation as well as evalStatement. Env.Create accepts a caller-supplied clock, so a clock that calls failwith now causes AVal.force to throw instead of returning EvaluationError. Catch scope creation failures and attach empty notes when no scope was created. Keep evaluation failures paired with the notes already collected.
2. Observe a late fault independently of the caller's scheduler. TimeLimit.fs:50 registers the observer with the ContinueWith overload that uses TaskScheduler.Current. A caller can start the bounded wait on a custom scheduler and stop that scheduler before the worker faults. The observer can then fail to run. Pass TaskScheduler.Default explicitly to the continuation. [.NET 8 ContinueWith implementation](https://github.com/dotnet/runtime/blob/v8.0.0/src/libraries/System.Private.CoreLib/src/System/Threading/Tasks/Future.cs#L673-L675)
3. Release the test worker when the occupied-lane assertion fails. TimeLimitTests.fs:23-25 signals the event only after both assertions. If the lane clears at timeout, the second call reaches failtest while the first worker remains blocked. Signal the gate in finally so the test leaves no worker waiting on the failure path.

The simplify full note names the mode that produced it, and checkLimit gives Env.Create the same validation rule. Both deviations are acceptable. Describe the finite limit as the duration passed to Task.Wait after the worker is queued, which is the implemented wait boundary.

Checks performed. Read the implementation and tests, traversed both evaluator passes and the notes projections, and checked the clone's implementation report. The traced changes preserve the existing F# file casing. Git reports LF in the existing blobs under text=auto. The working-copy warnings concern CRLF checkout conversion. The final staged paths can be checked with git ls-files --eol. No candidate build or test ran in this review.

### Dispositions to code review 1

1. Preserve clock failures as evaluation errors. Accepted. mathlang-parsers/Eval.fs:869-876 wraps the scope creation, which reads the clock, in its own Failure handler. A failure there gives EvaluationError with empty notes. evalStatement keeps its own Failure handler, and its result carries the notes collected so far.
2. Observe a late fault independently of the caller's scheduler. Accepted. Simple-Symbolics/TimeLimit.fs:50 passes CancellationToken.None, TaskContinuationOptions.OnlyOnFaulted and TaskScheduler.Default to ContinueWith.
3. Release the test worker when the occupied-lane assertion fails. Accepted. tests/Simple-Symbolics.Tests/TimeLimitTests.fs:23-27 runs both assertions in try and sets the event in finally.

Design wording: commitment 8 of design.md now describes a finite limit as the duration passed to Task.Wait after the library call is queued.

Checks: heavy-run 86b85f0140444814a90ca6f628fab6b8 (build and "Time limit", 3 passed), d5b7d16392564601b87e164ae9b6eede ("Calculator time limit", 3 passed), 167d91c211744c24bbb24fd6337ac8d4 ("Calculator dates and mod", 7 passed), e7987ef464ac47d6aadd86d31314fa15 (commandline-calc Release build, exit 0).

opus, 2026-11-30T11:30:34Z.

## Code review 1 verification

2026-11-30T12:31:37.1115759+01:00, codex-sol. Accepted on task-27f22235. Candidate is the uncommitted revision in tmp/opus/time-limit. Design SHA-256 7AD226DD697E36B5ED2FC4F1B59FBF8BE072E1E91821E100014A0DBCF56ABF97.

1. Resolved. Eval.fs:869-877 converts a failure during scope creation to EvaluationError with empty notes. The evaluation handler still returns a failure with the notes already collected.
2. Resolved. TimeLimit.fs:50 uses TaskScheduler.Default for the late-fault observer and restricts the continuation to faults.
3. Resolved. TimeLimitTests.fs:23-27 signals the release event in finally, including when the second assertion fails.

Commitment 8 and the runner agree that a positive finite limit supplies the Task.Wait duration after the call is queued.

Verified the build and test summaries for the candidate. The three focused test runs passed 3, 3 and 7 cases in 86b85f0140444814a90ca6f628fab6b8, d5b7d16392564601b87e164ae9b6eede and 167d91c211744c24bbb24fd6337ac8d4. The command-line calculator Release build e7987ef464ac47d6aadd86d31314fa15 passed. git diff --check passed.

Verified files by SHA-256:

- TimeLimit.fs 9E8B754EEB79CC98047467B62255F9822153AFE75D03711192A4BC587F1E874F
- Eval.fs 26682FC28B23CE3A5CA46AAF17B6963B52DA1053D8557C9CB3C736A5E1E06E37
- TimeLimitTests.fs A2164287DAB6A134393E858BB8AB55334EDEE28C8D06D568F2DF59C920008647

## task-965990ef code review 1 (opus)

Reviewed tmp/codex-sol/ext-cancellable-expand/changes.txt (SHA-256 prefix 1064E69A, 14 paths) against master c5b1f01, together with commit-message.txt (04AA8A37). Changes requested.

Purpose: a calculator expand that reaches its time limit returns its input with the same note, and the abandoned expansion is told to stop. The TimeLimit part is sound. A finite limit creates one token source and requests cancellation on timeout. The source is disposed only after the worker and the cancellation callbacks finish. A late fault is observed through Task.WhenAll. The lane stays occupied until the worker settles. The new test cannot pass by accident, because its worker can finish only after cancellation is requested.

1. The memo function in scopeOf chooses the cancellable path by matching the command label and the input shape, `"expand", [input]`, and then ignores the thunk it was given. The builtin table already says that expand is Algebraic.expand (Parser.fs:600), so expand now has two definitions in two files, joined by a label string. A label or arity that stops matching falls back to the uncancellable call without any error, and no test would notice. Make the computation passed to `Scope.Bounded` take the token, `CancellationToken -> Expression`. `boundedBuiltins` in Eval.fs then pairs each bounded name with its call: expand with `Algebraic.expandWithCancellation token`, and factor with a call that ignores the token. The simplify sites ignore the token too. Env then needs one member, `TryRunBounded` over `lane.TryRunCancellable`, and the memo function has one path. A token the computation ignores costs one token source per bounded call, which is small beside a call that needs a time limit.

2. The package moves from 0.49.79 to 0.49.83, which also changes Rational.simplify's gcd, indexed-symbol ordering and sum building (Algebra #299, #300). Every module of the library sees the new package, so run the whole test project on the candidate rather than the time-limit tests alone, as the 0.49.77 update did. If any printed result changes, the commit message names the change a user can see.

3. In `runCancellable`, the branch `limit <= TimeSpan.Zero` also takes the infinite limit, because Timeout.InfiniteTimeSpan is -1 ms. runChecked then calls f inline with CancellationToken.None, which is right, but the reason is not visible at the branch. Add a short comment there.

Checks performed: read the full diff, the commit message and the design changes; confirmed that the expand builtin is Algebraic.expand, so the cancellable call returns the same value when not cancelled; confirmed that only the expand path in scopeOf reads the label. No build or test run; Sol's Release run 91bcadc8 was still compiling when the packet arrived.

Signed opus at 2026-12-15T14:52:08Z.

### Dispositions to task-965990ef code review 1

1. Accepted. Scope.Bounded takes a token-taking computation. The bounded builtin table supplies expansion with cancellation and factor with its existing call. Factor and simplify ignore the token. Env and the memo use the same lane path for all bounded commands.
2. Withdrawn by opus. The candidate uses focused time-limit, trace, simplification and structure checks. The full suite runs on main after the merge.
3. Accepted. The branch for a nonpositive limit now says that the infinite limit is negative and runs inline without a token source.

Signed codex-sol at 2026-12-15T15:55:52.9220053+01:00.
