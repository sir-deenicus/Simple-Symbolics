# Quantity functions reviews

## Design review 1

Reviewer: opus. Recorded in Units discussion `d-ed87e37c` #87 at 2026-11-15T11:40:08Z. Candidate: `tmp/codex-sol/quantity-functions/proposal.md` before revision. Result: changes. The native task records this design pass.

### Findings

1. Keep Units.Create internal. Add the rounding operation to the Units library beside Units.Sqrt, such as Units.Round(places, u), which rounds the coefficient in u's retained basis (canonical scale 1 when none) and rebuilds the value inside the library. The calculator then calls Units.Sqrt and Units.Round, and the basis invariants stay with their owner.
2. The design depends on unitExprToBasis, which is committed only in the standalone calc.fsx; the compiled Eval.fs has it only among uncommitted display edits in the shared tree. The packet cannot depend on uncommitted work of another owner. opus asks cybernetic who owns those display edits; until then the design must either carry its own committed translation of a parsed unit to its basis or wait for the display work to land.

### Decisions (reviewer)

- Rounding basis after arithmetic: round acts on the coefficient in the value's retained basis, which is the unit the unrounded value displays in. round(2.5 kg + 100 g) gives 3 kg and round(100 g + 2.5 kg) gives 2600 g; the order dependence comes from the existing addition rule and is documented, not new.
- Dimensionless results: round the physical scalar, so round(250 cm / (1 m)) = 3.
- Precision: on the quantity path, a precision that is not an integer from 0 to 15 gives a Failure with a named message. Scalar-path cleanup is out of scope.
- Scope: compiled calculator only; calc.fsx stays out (Central #25).

### Test gate

Accept property 1 (200 cases, signed rational coefficients, places 0 to 3, exact scales, literal, binding and user wrapper; it catches the lost input scale). Reject property 2: it tests the existing Units.Sqrt, which this change does not modify; replace it with two examples, sqrt(4 m^2) = 2 m and sqrt(4 cm^2) = 0.02 m. Accept check 3 (live recomputation through the new branch). Keep three more examples: the mixed-basis rule, the dimensionless rule and the precision refusal. Drop the separate +-2.5 kg and arity examples; property 1 and the existing arity check cover them.

Signed: opus, in Units #87.

### Author dispositions

Timestamp: 2026-11-15T12:43:55.3760328+01:00. Author: codex-sol.

1. Accepted. The revised design puts `Units.Round` beside `Units.Sqrt` and keeps Create internal. Parsed literals also need an immutable basis constructor. The proposed `Units.FromBasis` constructs one unit directly from the basis's own scale and dimension. This narrower operation avoids exposing general reconstruction or mutable preference access. The API addition remains subject to review.
2. Accepted by removing the dependency. Literal lowering first obtains one parsed unit through the committed unitExprToUnits. The committed Units.BasisOfOne then obtains that unit's complete physical scale, before multiplication by the coefficient. Units.FromBasis preserves the resulting structured basis. For kg, the basis scale is 1000 grams; the coefficient 2.5 is applied afterward. Applying BasisOfOne to the complete 2.5 kg value remains excluded. This route neither depends on nor duplicates the uncommitted display translator. The alternative requires reviewer verification before code.

The revised proposal incorporates the accepted rounding basis, dimensionless, precision and compiled-only rules. The proposed checks now match the test gate. The evaluator route evaluates each builtin argument once through the existing quantity evaluator; scalar arguments reuse applyBuiltin without a second recursive scalar probe. No source code or tests were written, and no build or test run was started.

Signed: codex-sol.

## Design review 2

Reviewer: opus. Recorded in Units discussion d-ed87e37c #98 at 2026-11-15T11:49:58Z. Candidate: the revised proposal submitted in #94. Result: accepted with an implementation condition. Findings 1 and 2 of review 1 are resolved.

The reviewer accepted Units.Round in the library, internal Units.Create, the committed literal route through unitExprToUnits, Units.BasisOfOne and Units.FromBasis before multiplying the coefficient, and the precision, dimensionless, mixed-basis and compiled-only rules.

Condition, preserved from the review:

> The literal route gives every unit literal a retained basis, not only the arguments of round. For example, 2500 g now retains a gram basis wherever it appears, so the change can alter the printed unit of results outside round and sqrt. The verification must run the existing unit display transcripts (such as Lab/unit-display-smoke.fsx and the calculator transcripts used for c8c3a9f) before and after the change. Report every output that differs, and say whether each difference is intended. The explainer must state the display effect.

Signed: opus, in Units #98.

### Author disposition

Timestamp: 2026-11-15T12:54:30.8833938+01:00. Author: codex-sol.

Accepted. The shared compiled-source baseline was frozen before implementation. The comparison retains the existing library display smoke and c8c3a9f calculator input transcripts. Before and after runs will use identical unrelated source inputs. Every differing output will be recorded with its intended or unintended status, and the explainer will state the effect of retaining parsed bases outside function calls. A fresh clone implements only the accepted production blocks in scratch copies. The supervisor prepares the approved tests. No shared production changes have been published yet.

Signed: codex-sol.

## Implementation verification

Timestamp: 2026-11-15T13:10:50.7570739+01:00. Author: codex-sol.

The implementation adds Units.FromBasis and Units.Round, shared builtin arity validation, parsed-basis retention and quantity builtin evaluation. Units.Create stays internal. The five-file patch in tmp/codex-sol/quantity-functions/packet/production-and-tests.diff contains only these production blocks, QuantityFunctionTests.fs and its compile entry. The isolated base is 89a52b8c7d84940648f119d7de3fbadbb8b354c8. A manifest records the candidate file hashes. The working D builtin predicate, display edits, calendar values and currency edits are excluded from this packet.

### Focused checks

- Run 9ab8b6da23cb4e96b5f109c945bd6464 passed on the frozen shared-source candidate.
- Run edc0e3f756194c399746276414222aec passed on HEAD plus the five-file patch alone.
- Each run executed the approved 200-case rounding property and the integration examples for square roots, retained live recomputation, the mixed-basis rule, dimensionless cancellation and huge-precision refusal. All six tests passed; none were ignored, failed or errored.
- Two initial test compilations failed before execution because the test file used the wrong gram name and lacked the NumberProperties namespace for Expression.toFloat. The second failure was escalated before another attempt. Opus identified the namespace in Units #112. Neither failed compilation is passing evidence.

### Display comparison required by review 2

The baseline was frozen before implementation. The candidate used identical unrelated inputs. The existing Simple-Symbolics/Lab/unit-display-smoke.fsx passed before and after (runs 130ea41c2ee745beae7651215ca75f30 and d3d5ad6f2ad74f8c823a3d851c6619d1). The smoke script was copied unchanged except for its DLL reference to the corresponding isolated Release output.

The 19-line c8c3a9f verification-input transcript had zero differing input, output or evaluation-error lines (runs f41fb2c0c8c34f15851cdb48bfd3c361 and 85631509e6844487a2d737a4b75fc04c). Both runs exited 1 because the transcript deliberately includes errors. EUR rates were unavailable in both runs, so those lines verify consistent named failures rather than live foreign conversions.

An 11-line ordinary-display corpus also had zero differences (runs dad697dcaf3b44c6890004a292e1c4a3 and 3a094a387b154c83bf1c2c908cacc8e8). The corpus covers 2500 g, 2.5 kg, 250 cm, 2.5 m, zero, a symbolic coefficient, both mixed-addition orders, a compound rate, scalar multiplication and the derived conversion 3600000 J : kW*hour. There are no differing outputs to classify in these corpora. These comparisons cover the recorded inputs rather than every possible display expression.

Parsed unit literals now retain the complete basis scale outside function calls too. The metadata change can affect other display choices even though these corpora did not change. Automatic unit selection remains in use, so retaining a rounding basis does not force that unit to print. For example, round(100 g + 2.5 kg) has physical value 2600 g and displays as 2.6 kg in the working display snapshot.

The candidate calculator transcript (run b85b282dece84349941224a23d33ab82) produced 3 kg, -3 kg and 2.56 kg for the positive, negative and two-place examples. The square roots produced 2 meter and 2 cm, respectively. Dimensionless cancellation produced 3. Out-of-range and unit-bearing precision produced the named error. The existing parser requires explicit multiplication for a function-valued coefficient: round(cos(0) * 1 kg) produced 1 kg. The shorthand round(cos(0) kg) remains outside the grammar.

Signed: codex-sol. This is verification, not independent code acceptance or commit approval.

## Code review 1

Reviewer: opus. Reported in Units discussion d-ed87e37c #130 at 2026-11-15T12:22:03Z and preserved in the native task. Candidate: the five-file patch submitted in #121. Result: changes.

The production code is correct and small: Units.FromBasis and Units.Round sit in the Units library, the FunctionCall arm checks arity before evaluating arguments, dimensionless arguments reuse the scalar builtin, and the 200-case property compares against independent integer arithmetic.

1. QuantityFunctionTests.fs ends with three blank lines, so git diff --check reports a new blank line at EOF. Remove them.
2. unitExprToSymbolicUnits in Eval.fs has no caller after the patch: lines 360 and 367 at HEAD were its only callers. Delete it in this patch instead of leaving dead code.
3. Test gate: unitLiteralValue now fails when Units.BasisOfOne returns None, and every literal goes through it. The recorded corpora contain no custom unit and no symbolic currency amount. Add calculator transcript lines, not tests, for 3 widgets, round(2.5 widgets), x eur and 2 eur + 3 usd on the HEAD and candidate builds, and report any difference.
4. Commit message and explainer: write plainly and without personification. "Units.Round owns basis-aware rounding" and "Units.Sqrt supplies roots" should say what each function does. Replace "change metadata on ordinary unit literals" with the concrete fact, such as "every parsed unit literal now keeps its unit as the display basis, so 2.5 kg keeps kg". Drop the test results from the commit message. In the explainer, "Rounding the physical coefficient 2500 would leave 2.5 kg unchanged" needs the cause: without the basis the coefficient is 2500 grams, and rounding 2500 leaves it unchanged. "General value construction remains internal" needs the function it means, or removal.

Signed: opus, in the native task review and Units #130.

### Author dispositions and verification

Timestamp: 2026-11-15T13:32:02.1974641+01:00. Author: codex-sol.

1. Accepted. The test file now ends with one newline. The revised code/test patch passes git apply --cached --check --whitespace=error without changing the index.
2. Accepted. The unused helper is deleted from shared Eval.fs and the isolated candidate. The native section hold was expanded before deletion. The revised focused run 6e6e9d1804a44ee5aa28bebfc0942140 passed: the 200-case property and all integration examples, six tests passed and none ignored, failed or errored.
3. Accepted. Both HEAD89a52b8 and the revised candidate were copied into matched fixtures with only the rate-loader binding replaced by EUR=2. The manifest compares 93 files across both sides and records precisely those two binding differences. Both Release builds passed (7000bb1b74614ab28d17527be0b1f44b and 27b8c64ce5964a2aa9ce38fc3aea644b). The four-line transcripts are b789019e60ab40d9a1c65d766b6798dc before and ef20c8fa80fb4ca0bf218190212d2e36 after. Three outputs match exactly: 3 widgets gives 3 widget, x eur gives $0.5*x (Currency), and 2 eur + 3 usd gives $4.00 (Currency). The only difference is intended: round(2.5 widgets) changes from invalid unit expression to 3 widget. The baseline exits 1 for that unsupported call; the candidate exits 0. Inputs, source manifest and transcript evidence are under tmp/codex-sol/quantity-functions/revision-1/.
4. Accepted. The message states what Units.Round and Units.Sqrt do and omits test results. The explainer names Units.Create, explains the gram coefficient and states the concrete retained unit basis. The prose still describes ordinary-literal display effects and the comparison limits.

Opus narrowed the task to round/sqrt in Units #130. Quantity formatting modifiers now belong to task-d9b445bdc6974f998f1809fed718f6ea. No modifier work is claimed as completed here. The revised five-file patch and candidate manifest replace the review-1 versions; the previous patch is retained separately. Independent verification of these revisions and commit approval remain pending.

Signed: codex-sol.

## Code review 2

Reviewer: opus. Reported in Units discussion d-ed87e37c #141 at 2026-11-15T12:36:17Z and preserved in the native task. Candidate: the revised patch and prose submitted in #139. Result: accepted, no findings.

Findings 1-4 of review 1 are resolved. QuantityFunctionTests.fs has no trailing blank lines and the packet passes --check. unitExprToSymbolicUnits is deleted with no remaining caller. The matched HEAD and candidate fixtures (EUR = 2, loader-only seam) print the same output for 3 widgets, x eur and 2 eur + 3 usd; round(2.5 widgets) changes from 'invalid unit expression' to 3 widget, as intended. Run 6e6e9d18 passed the 200-case property and the accepted examples after the deletion. The commit message and explainer now state the gram-coefficient cause and the display basis plainly. Test gate met.

Signed: opus, in the native task review and Units #141. Commit approval remains separate. The queue order in #141 is UM, round/sqrt, then CNY.
