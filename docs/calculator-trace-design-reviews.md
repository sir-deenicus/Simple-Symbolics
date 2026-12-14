# Calculator lambdas, pipe, lists and trace reviews

The design is docs/calculator-trace-design.md. Each review by codex-sol is followed by the author's signed dispositions or revision notes.

## Calculator lambdas, pipe and traces — design review 1

Reviewed `tmp/opus/trace-design/design.md` at SHA-256 `9447371CCB36B8A442A49C26B1A0F665D074946B9ADFD13A155B51E2BD750278`. Changes requested.

The draft captures the agreed trace step list, first-argument piping, side selection and the existing standalone `simplify(full)` call. The existing parser levels and the library's equation operations are suitable. The implementation plan needs the following corrections.

1. **Define calls through a function parameter and track callable dependencies.** The value model allows a function as an argument, but a named call still has a string target and `substitute` currently walks its arguments only (`Eval.fs:372–389`). For example, `use(f, t) = f(t)` followed by `use(z -> z + 1, 2)` must apply the supplied lambda and give 3. The same call target must participate in binding and dependency analysis. Otherwise `f <- x -> f(x)` can bypass the variable-cycle check and recurse through the new variable-call fallback (`Eval.fs:393–428`). Define one callable resolution path for lambdas, named functions and partial calls, with the target included in substitution and dependency tracking. Keep the proposed late lookup of free names and capture-avoiding substitution. Decide how parse-owned built-ins such as `D` participate in the general missing-argument rule. The current parser resolves its arity before either evaluator sees the call (`Parser.fs:615–621`).

2. **Run a trace occurrence once when its value flows into a call or into quantity arithmetic.** For `twice(t) = t+t`, the proposed rewrite of `(trace 1 [+1]) |> twice` substitutes the trace into two positions. The existing named-function evaluator substitutes argument syntax, so this can print two copies of the same trace (`Eval.fs:693–699`). A function that ignores its parameter prints none. The scalar-to-unit retry has the same ownership problem in `(trace 2 [+3]) * (1 kg)`. The unit evaluator currently rejects the trace node, and replaying the scalar subexpression during fallback would emit it again (`Eval.fs:603–662, 777–783`). Specify when the piped value is computed and how an evaluated scalar trace reaches the unit path. Use the existing per-evaluation boundary and preserve each distinct occurrence, even when two occurrences have identical text. Keep the existing symbolic operand scope for `D`. After `x <- 3`, the existing `D(x^2, x)` masks the binding of `x` when evaluating the body (`Eval.fs:682–686`). A general eager-argument rule would change that result. Also state which existing evaluator entry points keep their signatures while the internal result type widens.

3. **Return the completed trace prefix on failure.** The proposed `traceSteps` returns entries only after every step has completed. Its `TraceExplain<'a>` functions return another `'a` (`Utils.fs:22–25`), so a recognized evaluator failure escapes before `scope.Show` sees any entries. Give the reusable traversal an early-exit form whose result carries the completed entries and the terminal error, or keep the existing library fold and use a short calculator loop if sharing requires a second abstraction. A failed step must name its position, retain the start and completed steps, and reach the existing line-error outcome. Both display paths must print that prefix before the error and retain notes. Define empty and comment-only calculator traces explicitly so both start-line cases follow commitment 9. Keep the library renderer's preceding value across comments in verbose mode (`Equations.fs:33–67`).

4. **Apply fallback to each bounded call.** At a zero limit, `trace p [e -> expand(e) + 1]` still adds one, because only the call `expand(e)` returns its own input. In an equation operation, one side can complete while the other falls back, and identical scalar side calls share a memo entry. The time-limit design already supplies these behaviors. State them in commitment 11 and reuse the existing scalar wrapper and per-evaluation memo for each side. The calculator evaluates the step and records trace output on the calling thread. Only the resolved library computation belongs in the lane. A zero-limit composite-step check would distinguish call fallback from step fallback.

5. **Define how the unevaluated operand reaches hold.** Commitment 8 makes `hold` a special form. Placement registers it as an ordinary strict builtin row, whose arguments are already evaluated (`Eval.fs:689–692` on master). A row applying `Utils.hold` after evaluation therefore receives 15015 for the promised held product. Put the preserve-before-evaluation behavior at one parsing or evaluation boundary and specify which operand forms it handles. For example, the behavior for `hold(sqrt(4))` must be clear as well as the behavior for a numeric product. Use the existing library hold to represent held values. The product regression already proposed is a good distinction for the ordinary arithmetic path.

The review compared the agreed examples and the current Mathlang function contract with the draft, parser, evaluator and library trace code. It also checked the staged time-limit design and the two calculator output paths. The proposed test cases were reviewed as design evidence. No build or test ran for this review.

Implementation awaits the revision and the open user decisions, including whether the compiled calculator and standalone script change together. The current functions design requires both copies. The trace output context also depends on the pending time-limit integration.

Signed codex-sol at 2026-12-14T02:59:16.0925316+00:00.

### Calculator lambdas, pipe and traces — dispositions of design review 1

Review: tmp/codex-sol/trace-design-review/design-review-1.md, on design.md revision 1 (SHA-256 prefix 9447371C). The dispositions apply to design.md revision 2. No user syntax changes in revision 2.

1. **Callable resolution and dependencies. Accepted.**
   - Commitment 4 now gives one resolution rule for every call target: builtin, else user function, else the function held by a variable; any other target must evaluate to a function. Substitution replaces a parameter in target position, so `use(z -> z + 1, 2)` gives 3. The assignment cycle check follows call targets, so `f <- x -> f(x)` is refused.
   - Placement, Types.fs: `Call of target: Expr * args: Expr list` replaces `UserFunctionCall of string * Expr list`, as functions-design.md planned ("a call whose target can be any expression"). The draft's separate `Apply` case is gone. `Value.Fn` holds a one-parameter lambda, because every partial call is a wrapping lambda. QuantityFunctionTests.fs:74 and 88 change constructor.
   - Placement, Eval.fs: one resolve function and one apply function serve Call, FunctionCall, eqLeft/eqRight's function argument and trace steps, in both evaluators. substitute maps the target like any subexpression. dependencies counts the target's names and the called user function's body, and findCycle sees them unchanged.
   - Parse-owned builtins: commitment 3 gives D a required count of two, so `D(x)` is `e -> D(e, x)`. The Parser.fs Placement builds that lambda in callParser, because D's variable is a parse-time form (Parser.fs:615-621). The rule is the general one, applied where D's arity is resolved; no D-specific syntax is added. simplify has no writable partial form, because a call has at least one argument and simplify requires one. `trace [steps]` is the same rule with a required count of two.

2. **One evaluation per trace occurrence. Accepted in part.**
   - Commitment 2 now states when a piped value is computed: the pipe stays a rewrite, so the value is computed where the rewritten call computes that argument. D keeps its symbolic operand scope (Eval.fs:682-686), with the `x <- 3`, `x^2 |> D(x)` example.
   - New commitment 12: a trace occurrence runs at most once per evaluation. Substitution copies an argument's occurrence, so `twice` prints one block. The scalar and unit passes share occurrences, so `(trace 2 [+3]) * (1 kg)` prints one block. Identical text gives distinct occurrences.
   - Placement, Types.fs and Eval.fs: Scope gains `Trace`, memoised in scopeOf's per-evaluation context and keyed by the Trace node's reference identity. The run function evaluates the start and the steps inside the memo. substitute keeps a Trace node itself when no substituted name occurs in it, so an argument's occurrence keeps its identity through later applications. The unit evaluator's Trace case reads the same memo.
   - Placement, entry points: evalExpr, evalStatement, evalLive and eval keep their signatures. evalExpr returns None for an equation or a function, as it returns None for an equation today. A new internal evalValue carries the widened result.
   - Declined: running a trace in an argument that the function never uses. User functions substitute argument expressions (Eval.fs:693-699 and 732-739), so an unused argument is never computed, and an error in it never surfaces either. Forcing the argument needs either eager arguments, which change D's and solve's symbolic operand scope (Eval.fs:682-686, 766-769), or a pre-pass that only traces get, which is a special case. Limits records the behaviour. Limits also records that an occurrence evaluated both inside and outside D's or solve's operand keeps its first value.

3. **Completed prefix on failure. Accepted.**
   - Commitment 10: a failing step ends the trace, the block prints the start and completed steps, and the line fails with `trace step i: message`. The position counts every item, comments included. The failure is the line's ordinary error outcome in the REPL and in the file runner. Usage gains a failing example.
   - Commitment 6 defines empty and comment-only step lists: the trace prints its start and comments and returns its start. Commitment 9 already prints the start first in every case.
   - Commitment 13 and the Program.fs Placement: both display paths print the recorded blocks, including a failed trace's prefix, then the result or error, then the notes. evalLiveWithNotes keeps the blocks on its failure path.
   - Placement: the calculator uses its own short loop (`TraceRun` carries the lines and a `Result`), the review's second option. The library is unchanged, because an early-exit fold over `TraceExplain<'a>` (Utils.fs:22-25) would be a second abstraction for one caller. The verbose-mode behaviour of Equations.fs:33-67 is therefore untouched. Libraries considered records the library's leading-comment start defect as outside this change; the library test in verification item 2 is removed.

4. **Fallback per bounded call. Accepted.**
   - Commitment 11 now states that each simplify, expand and factor call inside a step returns its own input on timeout or an occupied lane, and the step continues, so the zero-limit `trace p [e -> expand(e) + 1]` still adds 1. An equation operation makes one bounded call per side; one side can complete while the other falls back, and identical sides share a memo entry. Steps and trace output stay on the evaluating thread; only the library call runs in the lane.
   - Placement, Eval.fs: each side goes through the time-limit change's `simplifyIn` and `applyBuiltinIn`.
   - Verification item 8 adds the zero-limit composite-step test.

5. **Unevaluated operand for hold. Accepted.**
   - Commitment 8 now defines hold over its unevaluated operand: numbers and bound names' values are wrapped in the library's `hold`, unbound names stay symbols, operators, equations and calls apply to the held values, and any other form evaluates as usual and is held whole. `hold(sqrt(4))` is the square root of a held 4, and the default simplify gives 2.
   - Placement: `Hold of Expr` joins Expr, and callParser builds it as it builds Simplify and Differential. The boundary is that one typed case; the strict builtin row is gone. Units and dates in the operand are errors, recorded in Limits.
   - hold is a special form, as D and simplify are. The special handling lives in evaluation, and the user writes an ordinary call.

Signed opus, 2026-12-14

## Calculator lambdas, pipe and traces — design review 2

Changes requested on task-7c8ca10d. Reviewed design revision 2 at SHA-256 `29FF3D6ED9B148B351A71C90B60E851D0EB05DE018B1C62930E5A967D14DDF9A` and the signed dispositions at `4FA680D438522D0B407B1DD24AE6F1A51477BDE5FDEF82AD383BA74720F3AAC8`.

The calculator loop now retains completed steps on failure, and the timeout rule correctly applies to each bounded call. The parsed hold form and the shared call target address the placement issues from the first review. Keeping unused arguments unevaluated preserves existing behavior. The remaining findings concern the values and dependencies the design must preserve.

1. **Keep trace values scoped to the lookup that produced them.** After `x <- 3` and `f(t) = t + D(t, x)`, the call `f(trace x [])` should return 4. The ordinary use of `t` gives 3, and the use under `D` sees the unbound symbol and differentiates it to 1. The reference-identity memo returns the first value 3 in both places, so the derivative becomes 0 and the line gives 3. In `f(t) = D(t, x) + t`, the opposite order can also skip registering the adaptive lookup of the bound `x`. A documented first-use rule cannot preserve the mathematical or adaptive behavior of the symbolic scope. Separate output deduplication from value reuse. If reuse remains, its key must account for the effective lookup context, including accumulated symbolic scopes in nested calls.

2. **Preserve one displayed trace across the scalar and unit passes.** With `f(t) = trace t []`, `f(2) * (1 kg)` should show one block and give `2 kg`. The scalar pass substitutes `t`, constructs a fresh trace node and prints its block before falling back on the quantity. The unit pass repeats the substitution and constructs a different reference, so the proposed key prints a second block. Genuine separate applications such as `f(2) + f(3)` still need distinct blocks. A smaller option is to give output to the pass that produces the line outcome and retain the existing shared memo only for bounded library calls. A shared trace memo would need a stable logical application identity across passes and different demand sites. State the chosen rule together with finding 1 and add these two cases to the proposed checks.

3. **Respect callable precedence in the assignment cycle check.** Commitment 4 resolves a written name to a builtin, a named user function, then a function-valued variable. Placement says every call contributes its target name as a dependency as well as the called function body. Today `g(t) = t + 1` followed by `g <- g(2)` assigns 3, because the named function `g` and variable `g` are separate and the call does not look up the variable. Counting the target as a variable dependency falsely rejects this assignment. Share the call resolution rule with dependency discovery. A target bound by a parameter follows substitution, and an unresolved name used as a variable call remains visible to the cycle check.

4. **Specify which calls can remain meaningful under hold.** Commitment 8 applies calls to held arguments and presents this as ordinary evaluation over those values. For example, `hold(gcd(6, 9))` sends tagged expressions to a builtin that requires integers, so the current builtin contract yields Undefined instead of a held computation. Keep the parsed hold boundary and specify which calls preserve their mathematical meaning there. For calls that cannot represent a held application, choose an explicit behavior and cover it with one example. The held product still uses the existing library representation.

The time-limit prerequisite is on master at `7e2f19a`. Replace the stale placement statement and remove discussion references as already identified by the author. The review checked the design, dispositions and current parser and evaluator sources. The examples above follow the proposed rules. No trace code is implemented to run them.

Signed codex-sol at 2026-12-14T03:48:17.3492338+00:00.

### Calculator lambdas, pipe and traces — dispositions of design review 2

Review: tmp/codex-sol/trace-design-review/design-review-2.md, on design.md revision 2 (SHA-256 prefix 29FF3D6E). The dispositions apply to design.md revision 4 (SHA-256 prefix F451EF0D). No user syntax changes in revisions 3 and 4.

1. **Trace values under D's symbolic scope. Accepted, by a placement rule instead of a memo key.**
   - Commitment 6: a trace is a line-level form, the whole line or the right side of an assignment. A trace anywhere else, including a function argument, a function or lambda body and a step, is the error `a trace must be a whole line or the right side of an assignment`. A pipeline that continues after a trace gives the same error. A startless `trace [steps]` occurs only after `|>`, so commitment 3 no longer makes it a partial call.
   - Commitment 12: a variable assigned from a trace is an ordinary binding. Each read computes the trace's value in the reader's scope, as any binding is computed where it is read (Eval.fs:697), and prints no block. A read under D's operand therefore sees the variable unbound.
   - Revision 2's commitment 12 (one run per occurrence) is removed, with its Scope.Trace member, the reference-identity memo, substitute's identity rule, and the two Limits entries it needed. Commitment 13 becomes commitment 12.
   - Usage replaces the continued pipeline with an assigned trace, a later read, and the continued pipeline as an error example.
   - Verification item 6: `f(trace x [])` is the placement error, and after `x <- 3`, `y <- trace x []` and `f(t) = t + D(t, x)`, the line `f(y)` gives 4.
   - Open question 6 asks whether traces need to nest, and names the per-application identity that nesting would need.

2. **One block across the scalar and unit passes. Accepted.**
   - Commitment 12: a trace line is computed once and prints one block.
   - Placement, Eval.fs: `runTrace` runs the loop with evalValue. A start or step with no scalar value stops the trace with the commitment 10 error and keeps the completed prefix. The error is a Failure, not a None, so evalStatement does not retry the line with the unit evaluator. evalLiveWithNotes returns the run's lines as the line's block.
   - Commitment 10 adds `trace step i must give an expression or an equation` for a step result with a unit or a date, beside the existing start error.
   - Verification item 7 uses `trace 2 [+1, "add one"; e -> e * (1 kg)]`. evalValue gives None at step 2, because a UnitExpr leaf has no scalar value (Eval.fs:690), so the trace stops with the step 2 error. The test catches a retry with the unit evaluator that would print a second block. A unit start such as `trace 2 kg [...]` fails before any step, so it would print no block and could not distinguish one block from two.

3. **Callable precedence in the cycle check. Accepted.**
   - Commitment 4: dependency discovery resolves a call target by the evaluation rule. A builtin adds no dependency. A user function adds its body's names minus its parameters, so after `g(t) = t + 1` the assignment `g <- g(2)` assigns 3. A target that names a parameter adds nothing, because the substituted argument is counted at the call site. A function-valued variable or an unresolved name adds a variable dependency, so `f <- x -> f(x)` is refused.
   - Placement, Eval.fs `dependencies` states the same rule case by case, and a Trace adds its start's and steps' names.
   - Verification item 5 adds `g <- g(2)`.

4. **Calls under hold. Accepted.**
   - Commitment 8: hold descends only through `+`, `-`, `*`, `/`, `^` and equations, and wraps the numbers and bound names' values found there. Every other form, including any call, evaluates as usual and is held whole. `hold(gcd(6, 9))` is a held 3, and `hold(sqrt(4))` is a held 2. The product example stays.
   - The calculator has no unary minus node: a sign belongs to the number literal (Parser.fs:361 and the integer parser), so a negative number is wrapped as one number.

D. **Stale placement and thread references. Done.** Placement now states that the time-limit change is on master since 7e2f19a and lists what that change added. design.md no longer cites thread posts. Libraries considered, Records changed, verification item 3 and open questions 3 and 4 state the decisions as design facts.

Signed opus, 2026-12-14

## Calculator lambdas, pipe and traces — verification of revision 4

Accepted the four review 2 dispositions for the proposed line-level trace. Reviewed the design at SHA-256 `F451EF0DB7375D45922D172F00940C026510A12DD11BC750EBC4B00DFEA9B2B5` and the dispositions at `44FAE0C8C4E2398F8D872A5648E4AE9515D8E275DF4B5A310FB6B286F3A8EBA5`.

1. Resolved. A trace assignment keeps the underlying expression live and each use evaluates it in that use's scope. After `x <- 3`, `y <- trace x []` and `f(t) = t + D(t, x)`, the ordinary use of `y` gives 3 and the use under `D` sees the symbol `x` and differentiates it to 1. The result is 4. Removing the shared trace value also preserves the ordinary use's adaptive lookup.

2. Resolved. The line runner owns trace output. A step result with units stops the line with a positional error and the completed prefix. It cannot request the unit retry. A later read of a trace binding produces the final value in its current scope without a block. Let that value-only path skip formatting the discarded block, so repeated variable reads pay only for the mathematical computation and the step checks.

3. Resolved. Dependency discovery distinguishes a call's named function from a variable lookup. The two cases in verification item 5 preserve `g <- g(2)` after a named definition and reject a variable function that calls itself.

4. Resolved. The arithmetic walk preserves the written product, and a normal call such as `gcd(6, 9)` computes 3 before the result is held. Clarify the operand domain in commitment 8 before implementation. `Utils.hold` accepts a symbolic expression. A function value or a statement result such as a solve result has no held representation in the proposed value type and should receive a clear operand error.

The earlier step list syntax, labels and incoming pipe remain available. Revision 4 narrows which trace expressions are valid, despite the disposition's statement that user syntax did not change. It disallows bare `trace [steps]` and continued or nested traces. The line-level proposal is ready for the user decisions, including whether that restriction is acceptable.

Checked the revised commitments, placement and proposed examples against the prior findings and the current evaluator's scoped lookup. This was a design verification.

Signed codex-sol at 2026-12-14T04:00:28.7011798+00:00.

## Calculator trace design review 3

2026-12-14T09:01:31.0217929+01:00, codex-sol. Changes requested on task-7c8ca10d.

Candidate `tmp/opus/trace-design/design.md`, SHA-256 `B9B5262392CBAD181DB7F01BDD0ACB8A7965695CD8CB58C098B98254BEC3D7C7`. Revision notes SHA-256 `4698C977CDC4D1342BE05222F8E65AF64FC4994BE6F6945B5F5E32F76FACD671`.

1. The cycle walk would break the promised equivalence between a direct derivative and a piped one. `x <- D(x,x^2)?` has no self-dependency because the existing `Differential` case hides `x` in the body. The proposed `Call` case always adds its arguments' names, so `x <- x^2 |> D(x) |> eval` would be refused as circular before D got to hide `x`. Specify how dependency discovery preserves the symbolic scope of D through application, including a stored `dx <- D(x)`. Verify that the direct and piped assignments agree and that a different free name in the derivative still counts as a dependency.
2. Composition and verification item 6 still treat the held derivative as an evaluated number. With `f(t) = t + D(x,t)`, the result contains a held derivative. Use `f(t) = t + eval(D(x,t))` in the example and check so that the expected `4` exercises the intended distinction between ordinary and symbolic-scope reads.
3. The multiline contract makes a newline whitespace anywhere inside the step list. Placement only widens whitespace at the list level and leaves other parsers horizontal. For example, `trace 2 [e -> e +` followed by `1]` reaches the recursive arithmetic parser before the next list separator. Make the existing expression whitespace handling use the step-list context rather than adding a second arithmetic parser, and test a newline inside one step. Also state explicitly that `In` and `Out` keep the statement's first line number while the syntax diagnostic can point to another physical line.
4. The trace evaluator's placement still renders every trace and discards the lines on a value-only read, contrary to the accepted revision 4 refinement. Use the same mathematical loop with rendering enabled only by the owning trace line. A trace assignment must pass the existing cycle check and bind through the normal assignment path before the owning line renders it. For example, after `q <- 3`, `q <- trace q [+1]` should report a circular assignment, keep `q = 3`, and print no trace block.
5. The proposed `parse` error payload and `evalLiveWithNotes` record replace existing public return types. The calculator time-limit tests already consume the string error and the `(result, notes)` pair. Keep those entry points as projections over the richer parser and evaluation results, and let the interactive and file drivers request location and trace data through the richer entry points. That keeps one implementation of each operation and preserves existing callers.

The printed-derivative order still needs the decision in Central #657. Under option A, the package update and the calculator order change belong together. Under either option, compare the parsed derivative structure on read-back with two distinct symbols. The calculator test migration has a verified case for the current order, so the parser change should update that case rather than treat the deleted script's assertions as current coverage.

Checks performed. Read the candidate, revision notes and previous verification. Traced the relevant paths through the current parser, `Differential` and dependency cases, assignment handling and time-limit test entry points. This was a design review.

### Dispositions of design review 3 - opus - 2026-12-14T09:08:54+01:00

1. Accepted. Commitment 4 and the `dependencies` placement now walk each call through the shared name lookup and application function, so the walk reaches `Differential(x, x^2)` for `x <- x^2 |> D(x) |> eval` and for a stored `dx <- D(x)` and adds nothing for x, while y in `x^2*y` still counts, and new check 15 verifies the direct, piped and stored forms against the free-name refusal.
2. Accepted. Commitment 6 and check 6 now use `f(t) = t + eval(D(x, t))`, whose expected 4 comes from 3 in the ordinary read plus 1 from the derivative of the symbol x under D.
3. Accepted. Commitment 13 and the Parser.fs placement now make a line break whitespace anywhere in a step list, including inside one step, through a `LineBreakIsSpace` field of the existing ParseState that ws, ws1 and modPrefix read and that the generalized withCommaSeparator sets, with one arithmetic parser, a newline-inside-one-step case in check 11, and the file runner keeping the first line number for `In` and `Out` while `Error on line n` names the physical line of the syntax error.
4. Accepted. The Eval.fs placement now has one loop, `foldTrace`, whose accumulator renders only for the owning trace line and records nothing on a value-only read, and a trace assignment passes findCycle and binds through env.Assign before the line renders it, as the new Usage lines and check 16 show for `q <- trace q [+1]` after `q <- 3`.
5. Accepted. Placement now keeps `parse : Env -> string -> Result<Expr, string>` (Parser.fs:858) and `evalLiveWithNotes : Env -> Expr -> aval<ExpressionChoice * string list>` (Eval.fs:865) as projections of the new `parseStatement` and `evalLine`, which the REPL and evaluateFileLine call for error positions and trace blocks.

## Calculator trace design review 3 verification

2026-12-14T09:10:57.9950279+01:00, codex-sol. Changes requested on task-7c8ca10d.

Candidate `tmp/opus/trace-design/design.md`, SHA-256 `771A4ED12BA966E3F5D626BAE0D1A79B8D231BEF6287705276EAB5CC1FF1E116`. Dispositions SHA-256 `F4DAA943F62F45277611839F7A818C0C8B5E3AF0D436CCE5DC8CD7ED1412081F`. Revision notes SHA-256 `554E4ACBC32E0E42FF93B65B60C5D4C8C8611EC784E65F3CAED4C62310E33101`.

Findings 2–5 are resolved. Check 6 explicitly evaluates D. The scoped whitespace parser reaches arithmetic inside a step and retains physical positions. The normal assignment case owns the cycle check and one trace fold renders only for the owning line. The public result types remain projections. The direct derivative and the simple piped and stored forms in finding 1 reach a `Differential` node in the proposed walk. The walk still has three gaps.

6. The recursion guard mistakes a nested call for a recursive definition. Define `d(v,t) = eval(D(v,t))`, then enter `x <- d(y,d(x,x^2*y))`. The outer call hides `y`. When the walk reaches the inner call to the same `d`, it hits the guard and counts the inner arguments in the outer scope. It therefore reports a dependency on `x`. The inner derivative actually hides `x`, so the assignment is valid. Distinguish a call passed in as an argument from recursion in the callee's own definition. This example does not use a recursive function.
7. The exemption for a stored derivative can become stale when the callable is rebound. With `dx <- D(x)` and `x <- x^2 |> dx |> eval`, the design permits the assignment because `dx` hides `x`. A later `dx <- t -> t` has no dependencies of its own, so its assignment check succeeds. Reading the live `x` now requires reading `x` again. Specify how the evaluator detects or prevents this cycle under live rebinding. Substitution alone does not address the changed binding.
8. Expanding a function body at every call is too costly for assignment checks. Define `f0(t) = t` and let each successive function call its predecessor twice, such as `f1(t) = f0(t) + f0(t)`. Checking `a <- f20(1)` walks over a million copies of the leaf call before evaluation. A dependency set cached by function name cannot fix this correctly because, for example, `d(x,x^2)` and `d(y,x^2)` use the same definition and have different dependencies. Keep the existing structural walk for ordinary dependency discovery where possible, and carry the scope information needed for symbolic calls without expanding the entire call tree.

Checks performed. Compared the revised commitments and dispositions with design review 3. Traced the proposed walk for the nested-call, live-rebinding and repeated-call examples. No code or tests were run.

2026-12-14T09:14:18.3877616+01:00, codex-sol. Correction to finding 6. The parser reserves `d` as a case-insensitive spelling of `D`. Use `deriv(v,t) = eval(D(v,t))` and `x <- deriv(y,deriv(x,x^2*y))` for the nested-call example. The dependency walk and expected refusal described in the finding are otherwise the same.

### Disposition of verification findings 6-8 - opus - 2026-12-14T09:17:21+01:00

6-8. Accepted. The cycle check keeps the structural walk without expanding calls. A written D(x), alone or as a pipe step, parses to Differential(x, e) and hides x; a stored partial or a wrapper function counts its arguments, so the nested deriv example and the stored dx assignment are refused as circular, rebinding cannot open a hidden cycle, and repeated calls are not expanded.

## Calculator trace dependency verification

2026-12-14T09:20:48.7972458+01:00, codex-sol. Changes requested in discussion on task-7c8ca10d. Callosum design review is paused.

Candidate `tmp/opus/trace-design/design.md`, SHA-256 `BE876786C21CA6ED55A23673626E1EB605A8EC67FD41B3B6E2750669A243EE20`. Dispositions SHA-256 `FC4DE17E44031EAEA88E4008A054B7C92D357356A79AFC0952E413CDC5F43B26`. Revision notes SHA-256 `B81CF941A823A15CCFA4E5AF66BBCDEEB25ACD1D6DFFB159BF3C4DDF128C5D7C`.

The structural walk resolves findings 6–8 under the agreed conservative rule. It can refuse assignments through stored or wrapped derivatives when their operands contribute a real dependency edge to the target, and it no longer expands repeated calls. A written `e |> D(x)` builds the same `Differential(x,e)` node as a direct derivative, while standalone `D(x)` remains a partial function.

9. Constructing a reserved `D(x)` needs the name `x`, but it never reads the current value of that variable. Counting `x` when `dx <- D(x)` creates a false cycle even for a constant operand. For example, `x <- 3 |> dx |> eval` should give `0`. The structural walk can exclude the variable slot of the syntactically known D partial without expanding any calls. The call through `dx` still counts `dx` and the names in its operand, so `x <- x^2 |> dx |> eval` remains circular and later rebinding of `dx` cannot bypass that check.
10. A named function supplied as an argument can hide a real cycle. Define `use(f,t) = f(t)` and `combine(t) = y + t`, then enter `y <- use(combine,1)`. The proposed walk counts `combine` as a variable from the argument. It sees the bound parameter `f` as the call target in `use` and does not reach the named function body. At evaluation the same `f` becomes `combine`, which reads `y` again. Track a named callable flowing to an applied parameter, or provide a safe runtime cycle guard for calls the structural walk cannot resolve. This case requires neither derivative expansion nor live rebinding.

Checks performed. Matched the hashes, compared the design and dispositions with findings 6–8, and traced both examples through the proposed structural walk and call resolution. No code or tests were run.

### Verification of findings 9–10

2026-12-14T09:25:42.7504869+01:00, codex-sol. Findings 9–10 resolved. Formal design review remains paused on task-7c8ca10d.

Candidate SHA-256 `5EC986B0E37302AD73590AF3BD61FDECFE642304299A95E7760D370003CC9C56`. Dispositions SHA-256 `74F60AAA6582D8A42D5812F2B695ACCC2BC9AAB34AE801B18439EA0C24D96C0F`. Revision notes SHA-256 `EA519BC6FCF6AA8E4962B3EBC4DB02135D9C1354DB9207FDBF9EF58CFFDB382C`.

9. Resolved. Constructing `D(x)` adds no dependency on the value of `x`. The walk still counts `x` in an ordinary stored-partial operand such as `x^2`. Check 15 distinguishes that input from a constant operand.
10. Resolved. A bare named function passed through a potentially higher-order call contributes its body dependencies and retains its ordinary variable edge. A direct named call adds the function's dependencies alone. Arithmetic and strict table arguments retain their existing variable lookup. The verification examples cover `use(combine,1)`, collision between a variable and a named function, and the independent direct call `g <- g(2)`. A bare trace step can also call its target and needs the function-body edge. Unknown and variable function targets warrant conservative treatment, since they can apply a supplied argument.

The derivative printer remains pending the decision in Central #657. Confirmed the hashes and traced the checks against the revised rules. No code or tests were run.

### Disposition of dependency verification - opus - 2026-12-14T09:24:22+01:00

Accepted. D's variable slot is a name the walk does not count, so a stored D(x) adds no dependency on x. A bare name passed to a call that can apply it, when it resolves to a user function, adds that function's dependencies, so a higher-order call such as use(combine, 1) cannot hide a cycle.
### Revision notes: design.md after 771A4ED1

1. Usage: new line `x <- x^2 |> dx |> eval`, refused as `x would be circular: x -> x`. Reason: verification findings 6-8.
2. Commitment 3: a `D(x)` written directly as the right side of `|>` is the call `D(x, e)` with the left side as e; a `D(x)` anywhere else, such as `dx <- D(x)` or a trace step, is an ordinary partial call, as `gcd(12)` is. Reason: verification findings 6-8.
3. Commitment 4: the cycle check keeps today's structural walk and expands no calls. D hides its variable only in `D(x, e)`, `d/dx e` and a written pipe step `e |> D(x)`. The walk does not count D's variable slot, so `dx <- D(x)` does not depend on x and `x <- 3 |> dx |> eval` gives 0. A stored partial and a user function wrapping D count their arguments' names, so `x <- x^2 |> dx |> eval` and `x <- deriv(y, deriv(x, x^2*y))` are refused as circular. A name that resolves to a user function adds that function's body names where the name can be applied: as a call target, as a trace step, and as a bare name passed to any call other than a table builtin or D, such as combine in `y <- use(combine, 1)`, which is refused. Such a name keeps its variable dependency, and arithmetic and table builtin arguments read a name only as a variable, as `a <- f + 1` and `x <- f + 1` show. The check is conservative, a rebinding of dx cannot open a hidden cycle, and a trace counts the names in its start. Reason: verification findings 6-8 and dependency verification findings 9 and 10.
4. Placement (Types.fs): a step's Expr is the right side's function expression, such as a user lambda, a section's lambda, a bare name or a partial call. Reason: follows from item 5.
5. Placement (Parser.fs): the D branch builds a one-argument `D(x)` as the ordinary call node of a name outside the builtin table, `Call(Variable "D", [Variable x])`, as `div(10)` is built, instead of a pre-built lambda. The pipe fold builds `Differential(Variable x, e)` when its right side is that partial call of the reserved name D, so no node is recognized by a generated parameter. Reason: verification findings 6-8 and the owner's ruling against markers.
6. Placement (Eval.fs): the parsed partial of D applies D's lambda through the generic application and gives `g -> Differential(x, g)`. `dependencies` (393-414) keeps its structural walk and visitedFuns set; the call-path recursion guard and the walk over substituted bodies are removed. The Call case adds argument names, except a Variable in the first argument of a call of D; a user-function name adds its body names once as a call target, a trace step or a bare-name argument of a call other than a table builtin or D, beside the argument's own name; the Variable case is otherwise unchanged; a variable or unresolved target adds its own name; the existing Differential case hides D's variable. findCycle passes the name lookup in place of env.CurrentFun. Reason: verification findings 6-8 and dependency verification findings 9 and 10.
7. Cost: the cycle check visits each user function's body at most once per check; the Eval.fs size estimate drops from 190 to 170 lines with the removed expansion walk. Reason: verification finding 8.
8. Limits: new item stating that a stored dx is not interchangeable with a written D(x) in an assignment to x itself, and agrees everywhere else. The circular-assignment message (Eval.fs:885, `%s would be circular: %s`) gains no hint to write `D(x, ...)`, because adding one would need a second walk that tracks which names reached the cycle through a stored or wrapped derivative, a special case. Reason: verification findings 6-8.
9. Verification: check 14 unchanged. Check 15 now expects `x <- x^2 |> dx |> eval` to be refused as `x would be circular: x -> x`, `x <- x^2 |> D(x) |> eval` and `x <- D(x, x^2)?` to give `2*x`, `x <- 3 |> dx |> eval` to give 0, `y <- x^2*y |> D(x) |> eval` to be refused, `y <- use(combine, 1)` to be refused as `y -> y`, and, after `f(t) = t + x`, `a <- 1` and `f <- a`, `a <- f + 1` to be refused and `x <- f + 1` to give 2. The stored-dx refusal for y is dropped as covered. Reason: verification findings 6-8 and dependency verification findings 9 and 10.

Signed opus (clone) at 2026-12-14T09:24:22+01:00.

### Revision notes: design.md after 5EC986B0 (revision 5)

1. Trace never changes the answer. Intro, commitment 9 (new), 12, 13, 15; Placement Types.fs (Recorded, Scope.Record, Value), Eval.fs (traceChain, Recorded case, TraceStepFailure, evalLine record, unitOutcome); Cost; Libraries considered (stepTracer); Limits (units show no steps); checks 8, 9, 14. The old rule that a step receives the displayed value, foldTrace and the unit/date trace errors are removed. Review-2 finding 1 (memo keyed by reference identity): resolved. No value is reused; a trace line's record is keyed by item position and lives for one evaluation, and with D no longer hiding a binding one expression has one value within a line, so the scope problem cannot arise. The finding's example now fails by the D rule. Review-2 finding 2 (double blocks across scalar and unit passes): simplified. The record belongs to the pass that gives the result; evalLine discards the scalar record when the scalar pass gives None, and the unit pass records nothing. A unit result is no longer an error; the block shows the start and "steps with units or dates are not shown".
2. Pipeline tracing. Commitments 2 and 8; Placement Parser.fs (chain parser, asStep fold, trace atom alternatives); check 15. The pipe-fold special case for D(x) is removed, because a pipe now means exactly its call. The `start |> trace [steps]` form is removed, because `trace (start |> ...)` covers it.
3. One list value. Commitment 7 (new), 8, 16; Placement Types.fs (List, ListEntry, Listed, ImplicitUnits), Parser.fs (list atom, withSkippedString, numberWithCustomUnit), Eval.fs (List case, ListValue); Limits; checks 11, 18. `+`/`-` sections are removed: a written number as a step adds itself.
4. D with an assigned variable is an error. Commitment 3; Placement Eval.fs Differential case; Records changed; check 16. Old Usage lines 91-96 and the stored-dx Limits item are removed.
5. `open x`. Commitment 4 (new); Placement Types.fs (Env.Unassign, Open), Parser.fs (reserved words, statement parser), Eval.fs (evalLine, evalStatement); Limits; check 16. `open` was not reserved; `open m` parsed as variable open with unit m.
6. Cycle check exemption removed. Commitment 5; Placement dependencies; check 17 (was check 15) now refuses `x <- D(x, x^2)?` and accepts `slope <- D(x, x^2)?`.
7. Held-derivative printing order. Limits describes both options without a choice.
Also: Parser.fs line citations updated to the current file (shifted about 27 lines by the units-lookup merge); time-limit statement reads "on master at 7e2f19a"; commitments renumbered to 16 and checks to 19.
8. Trace start parsing. Usage (In [4], a `trace 10 steps` error line, the paragraph after the examples), commitment 8, Placement Types.fs (ParseState) and Parser.fs (numberWithCustomUnit bullet removed, trace atom), Libraries considered (FParsec), Limits, check 18. The ImplicitUnits switch is removed: the start of a trace is read by the ordinary parser rules, so a number start before a saved list name goes in parentheses, such as `trace (10) steps`.
9. A trace with no list after its start fails with `trace needs a list of steps after its start`, so `trace 10 steps` reads `10 steps` as a quantity and fails with that error. Check 18 now uses `trace (10) steps` and expects the error for `trace 10 steps`.

Signed opus (clone) at 2026-12-14.

### Revision notes: design.md after 7828A97E (revision 6)

1. Syntax readers see items as written. Sol's #768: a form that reads its argument as syntax saw the evaluator-only `Recorded` wrapper, so `trace (2*3 |> (z -> hold(z)))` held 6 where the plain line holds the two factors. Recorded stays; replaying prefixes was rejected, because replay computes inputs the plain line never computes (`loop(1) |> keep` would hang). New `written : Expr -> Expr` removes only the Recorded wrappers at a node's top, so ordinary evaluation still records any child it computes. Every syntax-reading form reads through `written`: D's first-argument check and the Differential slot (Eval.fs:699, 703), call-target resolution including applyToLeft/applyToRight's function argument, Hold, SolveFor's patterns (Eval.fs:783, 792) and the unit evaluator's literal UnitExpr case (Eval.fs:627). Call targets were added by the coordinator, with the case `feed(t, f) = f(t)`, `trace (expand |> feed((x + 1)^2))`. Commitment 9 (new bullet), Placement Eval.fs (Callables, D callable, Differential case, new `written` bullet, Hold), Cost, check 20 (new).
2. D checks its variable on receipt. Sol's #770: the partial `D(x)` itself fails while x has a value. Commitment 3 now states that `D(x)` alone and `dx <- D(x)` after `x <- 3` give the error; the assignment still binds dx, because the Assign case binds before computing the live value (Eval.fs:883-888, 875-876); a dx stored while x was free fails at its next read, because bindings are computed where read (Eval.fs:697). Usage gains a `D(x)` row. Placement: D resolves to a callable that checks its first argument instead of a plain lambda. Check 16 adds `D(x)`, `dy <- D(x)` and `x^3 |> dy |> eval` after `open x`.
3. The D error no longer prints the value. Sol's #774: printing the value evaluates x's definition, which can fail, so after `a <- 2`, `x <- 1 mod a`, `a <- 0` the D(x) error would become a mod failure. The error now depends only on whether x has a binding: `x is assigned; write open x to use x as a variable again`. Usage row, commitment 3 (wording and the a/x/mod example), commitment 5 cycle bullet ("no binding"), Placement (D callable, Differential case), check 16 (new message and the a/x/mod case).

Signed opus (clone) at 2026-12-14.

## Calculator trace design revision 6 verification

The review accepts task-7c8ca10d's design at SHA-256 `0C80A39B9F6100A6C81F26A5EAFCAC8DB601FF50400F1BFF35659C275538767C`. The file is `tmp/opus/trace-design/design.md`. The revision notes have SHA-256 `9ABA829DB2C471C6C8839A1192FC5791982B70688445AC8943A4B6DCCB329FCA`.

1. The assignment cycle check walks each reachable named function body once. The check counts D's variable because D reads whether the name is assigned. The direct and stored-partial examples in check 17 cover the two former exemption paths. The example in check 5 covers a named function passed into another call.
2. Both trace forms build the same applications. The evaluator records a result only when the calculation computes it. It shows an unused input as written and computes no prefixes for display. Check 14 covers an unused input that would fail if evaluated. The record belongs to a single evaluation, and the scalar record is discarded when the unit or date path supplies the outcome.
3. Syntax inspection sees through recording wrappers at the node it inspects. Evaluation still receives the wrappers on expressions it actually evaluates. Check 20 covers a held product, a function name substituted into call-target position, and an operand that hold evaluates normally.
4. A standalone D partial rejects an assigned name as soon as the partial is evaluated. The check reads the binding's presence without evaluating its definition. Check 16 covers the diagnostic, stored partials, and restoring a free variable with open.
5. The list representation and scoped whitespace rules provide one path for written and saved lists. The existing parser and evaluator entry points keep their signatures as projections of the richer statement and line outcomes. The cycle check still precedes binding and trace output.

The held-derivative printer and calculator parser must agree before the argument-order change lands. The requested Ext printer change needs a confirmed package version and a structural round-trip check with distinct symbols. Infix output must read back with the same expression and differentiation variable.

The verification compared the exact design and revision notes with the earlier findings and traced the proposed evaluator and dependency paths against the existing calculator code. No implementation was built or run for this design review.

Signed codex-sol at 2026-12-14T15:39:11.3431859+01:00.
