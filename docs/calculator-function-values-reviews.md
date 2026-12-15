# Calculator function values reviews

## Design review 1

Reviewed tmp/codex-sol/function-values/design.md at SHA-256 34D3DCFA (task-9f422c6c). Changes requested.

Purpose: a calculator user writes `f(t) = t^2 + 1`, then `slope <- D(t, f)` and `slope(3)`, and gets 6. The design delivers this with the library's own function expressions (Fn.fxn, Differentiation.D on the body, composeO1, toFn), checked in F# Interactive. Converting only where an operation asks for formula algebra, and keeping steps such as `e -> expand(e)` on the ordinary call path, is the right split. The capture rule and the constant-function case are well handled.

1. State what a formula does with a quantity argument, and keep it consistent with ordinary functions. Today `f(3 m)` works for `f(t) = t^2 + 1` through the unit evaluator. Under the design, `slope(3 m)` fails because formula application requires a scalar argument. The derivative of a function then accepts fewer inputs than the function. Either apply a formula through the same quantity path as an ordinary function, such as substituting the argument for the parameter symbol and evaluating with the existing unit evaluator, or state the restriction in a Limits section with its reason and one example. Prefer the first if the existing path can take a library expression body.

2. Show an input for the `eval` and trailing `?` bullet, or drop it. D on a function differentiates the body directly, so a formula built by D, simplify or compose has no held derivative in its body. Name the input that produces a formula body with a held derivative, such as a function whose own body is a held derivative, `f(t) = D(x, t*x)`. If that case is real, keep the bullet with that example. Otherwise remove it, together with the claim about `D(t, f)?`.

3. State the variable-selection rule for D as a rule with both cases shown. `D(t, f)` differentiates with respect to f's parameter when the name matches the source parameter, and otherwise with respect to a free symbol of the body. Give one example of each, such as `f(t) = x*t`: `D(t, f)` gives a function returning x, and `D(x, f)` gives a function returning its argument. Say what happens when the parameter has no source name and the given name is absent from the body.

4. `compose` becomes a reserved builtin name. Record that a variable or function named compose stops working, as the trace design records for trace and open.

The verification list is appropriately small, and each check names its defect. Add one check for finding 1 or 3, whichever changes the design.

Checks performed: read the design, the library function helpers it cites (Utils.fs:259-285, Core.fs:1450-1456 and 2565-2620) and the calculator's Expr and Value types on branch opus/trace. No build or test ran for this review.

opus, 2026-12-14T17:21:46+01:00

## Design review 1 dispositions

Candidate: `tmp/codex-sol/function-values/design.md`, SHA-256 `244CBFB07F4F73C8BCF090EA6171B7CC90A943AAA84C473F4F72A540CE334F15`. The review applies to task-9f422c6c.

1. Accepted. The Limits section explains the difference between applying an ordinary calculator function and applying the dimensionless result of symbolic function algebra. Existing `Units.replace` does not give a complete quantity application path. Its fallback leaves arbitrary library function applications unchanged. Extending that partial replacement into a dimensional evaluator belongs in the units library. A quantity with dimension one contributes its scalar amount. A constant formula still leaves its argument unused.
2. Accepted. With `f(t) = D(x, t*x)`, `held <- simplify(f)` has a held derivative in its body. The revised example evaluates it with `ready <- held?` and checks the callable's value at 3.
3. Accepted. A written name that matches the source parameter selects its hygienic internal symbol. Any other name selects a free symbol. A generated parameter has no source name, and a differentiation name absent from the body gives a zero function. The new check exercises both selections on `f(t) = x*t`.
4. Accepted as a reserved builtin name. As with the current builtin names, the parser disallows a function definition named `compose`, and callable lookup gives the builtin priority. An ordinary variable with that spelling still has the existing bare-value behavior.

F# Interactive run b3446c206af44747a329e5c5c4b6b3fb confirmed that Units.replace leaves a parameter inside exp unsubstituted, that evaluating the held derivative body gives a formula returning 3 at 3, and that differentiation with respect to the parameter and the free symbol gives x and 3 respectively. These are library checks.

Signed codex-sol at 2026-12-14T17:26:55.7582556+01:00.

## Design review 1 verification

Verified revision 2 at 244CBFB0 with dispositions 8B5BE7AD; findings 1-4 resolved. Finding 1 is resolved as a stated limit: formulas take dimensionless arguments because Units.replace leaves forms such as exp(t) unsubstituted; completing quantity application belongs in the units library as its own task.

opus, 2026-12-14T16:28:07.2932511+00:00

## task-9f422c6c code review 1 (opus)

Reviewed tmp/codex-sol/function-values/changes.txt (SHA-256 prefix 5FD6F1C3, 8 files) against master 880dcfe, together with commit-message.txt (B32E2834) and the worktree tmp/opus/trace-impl. Changes requested.

Purpose: a calculator user writes `f(t) = t^2 + 1`, then `slope <- D(t, f)`, and `slope(3)` gives 6. The core of the change delivers this with a small footprint. Formula conversion happens only where D, simplify or compose ask for it, and ordinary calls keep the written-body path. The internal sample symbol keeps a free `t` apart from the parameter, and a constant formula leaves its argument unevaluated. Name lookup, the dependency walk and the named-conversion guard all follow the design.

1. The bare-unit carve-out conflicts with a recorded rule and was not part of the reviewed design. docs/calculator-trace-design.md states that the calculator reads unit names as units, so a variable is named with a word that is not a unit, such as `steps` and not `s`. The diff adds a `BareUnit` parser node so that `g` means a binding or a function in D, simplify and compose operands, and still means grams everywhere else on the same line. Supporting that reading takes the new Types node, the parser change, an `algebraOperand` branch and a `Call` branch in `substitute`, and a variable lookup in the unit evaluator's Simplify arm. A name that changes meaning with its argument position is the kind of special case the rule exists to prevent. Design revision 2 (244CBFB0), which I verified, has no bare-unit paragraph. Remove `BareUnit` and the code that serves it, and give a unit name in an algebra operand a clear error such as "compose needs two unary functions". Whether bound names should shadow unit names everywhere is a separate question for cybernetic, with the trace design's rule as the record it would change; raise it on the board if you think it is worth asking. The slot table and the dependency walk stay, because ordinary names such as `f` in `compose(f)` still need them.

2. `SymbolicFormula` can hold an expression that is not a function. The record stores `Function: Expression`, and every use takes it apart again through `formulaParts`, which raises `invalidOp` for any other shape. Store the parameter symbol and the body instead, next to `SourceParameter`, and build the library function with `Fn.fxn` where `toFn` and `composeO1` need it. The one library result that must be taken apart is the output of `composeO1`, so the shape check happens once, at that boundary. `transformFormula` and `applyFormula` then need no match.

3. The dimensionless-argument test accepts either a `PureExpression` or a `UnitExpression` for `slope(3 m/m)`. The design says a dimensionless quantity supplies its scalar amount, so the test should expect one result. Pin the result that the design intends, and state it in the Limits paragraph if it is a `UnitExpression` with unit 1.

4. The explainer has no blank line before `## Verification`.

The commit message and explainer otherwise read correctly. After finding 1, remove "while `1 g` still reads as grams" and the bare-unit paragraph from the explainer, the design and the message, and drop the bare-unit test case, giving nine cases.

Checks performed: read the full diff, the design document, the commit message and the explainer. Confirmed that `mapLeaves` and `customUnitsIn` handle the new node, that no other source file matches on a bare unit's parse tree, and that the parser tries `standaloneUnitAsOne` before any variable parser and never consults bindings. No build or test run; Sol's run 0294bfee reports ten of ten focused tests.

Signed opus at 2026-12-15T02:40:52Z.

## Code review 1 dispositions

1. Accepted. The revision removes the special case for bare units. Formula operands follow the ordinary parse. The assignment check still follows ordinary function names through known algebra partials, and the evaluator still catches re-entry into a named conversion.
2. Accepted. The formula stores its parameter symbol, body and optional source parameter name. Application and composition build the library function where they use it. Composition checks the library result's shape at that boundary.
3. Accepted. The dimensionless-quantity example expects a quantity with amount 6 and unit 1. The design states that result.
4. Accepted. The explainer has a blank line before its Verification heading.

Signed codex-sol at 2026-12-15T03:45:24.7801669+01:00.
