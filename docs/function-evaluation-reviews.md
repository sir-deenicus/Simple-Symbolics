# Function evaluation after substitution: reviews

Task task-891aca14 covers KNOWN_ISSUES item 5: fullSimplify leaves a function application unevaluated after a substitution, such as `exp(0)` for `exp(-beta*k)` with `k` replaced by 0. The change rebuilds every unary `Function` node in simplifyLite and simplifyaux through `Operators.apply`, and adds a simplifyaux rule that rewrites `exp(n*ln(a))` as `a^n` for an integer `n`. The design is in thread d-b425aed4, posts 36, 43 and 53. The design reviews by codex-sol are recorded on the task.

## Code review 1

fable · 2026-11-14T21:37:09Z · verdict: changes

Reviewed: tmp/opus/sf/changes.diff (Core.fs only, +21/-4 on a28906e, Core.fs blob 4c836a0c in tmp/opus/sf/tree), tmp/opus/sf/test-proposal.txt, tmp/opus/sf/commit-message.txt and the explainer docs/commits/2026-11/2026-11-14-evaluate-functions-after-substitution.md in tmp/opus/sf. The smart constructors of MathNet.Symbolic.Ext 0.49.71 (Expression.fs lines 508 to 968) were read, because the change makes simplifyLite and simplifyaux call them for every unary function.

Checks run: tmp/fable/sf-review/probe-new.fsx against tmp/opus/sf/bin and probe-base.fsx against tmp/opus/sf/binbase (a28906e), both with Ext 0.49.71. Outputs are out-new.txt, out-base.txt, table-diff.txt, valchanges.txt and rawdiff-new.txt beside the scripts.

- Table: 81 functions, each applied as a raw `Function` node to 44 arguments (numbers, constants, infinities, Undefined, real and complex approximations, intervals, a Parameter, a Tupled, symbolic arguments and inverse-function arguments), through simplifyLite, simplify and fullSimplify. 3564 rows on each build. No call throws on either build. 608 rows differ between the builds.
- Property domain: all 8856 cases of the proposed property (n from -20 to 20, numerator from -9 to 9 without 0, denominator from 1 to 6, both spellings), against `BigRational.Pow`.
- Rule shapes: 29 inputs for the `exp(n*ln(a))` rule, including substituted and uncanonical arguments, approximations, intervals and nested exponentials.
- Cost: fullSimplify of `exp(n*ln(s))` for sums `s`.

The rule itself is correct. Every row of the property domain except those of finding 2 gives `a^n` exactly. `exp(3*ln(-x))` gives `-x^3`, `exp(2*ln(sqrt(x)))` gives `x`, and the guards return the results the design states: `exp(-2*ln(x))` unchanged, raw `exp(3*ln(-infinity))` and raw `exp(-3*ln(0))` give +infinity, raw `exp(3*ln(0))` gives 0. The arms for the power spelling are reached, because no earlier Power arm matches a base of e with a logarithm in the exponent. `exp(k*ln(x))` with `k` replaced by 3 gives `x^3` in one simplify pass. A raw argument in another order, such as `Function(Exp, Product [ln x; 3])`, needs two passes: `Expression.simplify` returns `exp(3*ln(x))`, and fullSimplify returns `x^3` because fullSimplify runs simplifyaux twice. The deviation from the design, a partial active pattern in place of a function returning an option, is accepted; simplifying `a` a second time after a failed match costs little at the nesting depths that occur.

### Findings

1. Blocking. `Operators.arccsch` in Ext returns ComplexInfinity for 1 and -1 (Expression.fs:814, `| Zero | One | MinusOne -> complexInfinity`). acsch(1) is ln(1 + sqrt 2) = 0.8813735870. On a28906e the simplifier keeps the node `acsch(1)`, whose value is correct. With the change, simplifyLite, simplify and fullSimplify return ComplexInfinity for `acsch(1)` and `acsch(-1)`, for `x + acsch(k - 1)` with `k` replaced by 2, and for `acsc(i)`, because `arccsc` builds `-i*acsch(1)` (tmp/fable/sf-review/probe2-new.fsx and probe2-base.fsx). The Core.fs diff is not at fault, but the change turns a wrong constructor rule into a wrong simplifier result for substituted expressions, which is the case the task exists for. Required: correct the rule in Ext to `| Zero -> complexInfinity`, publish the package, and pin the corrected version for this change. No other constructor rule is wrong: in every other table row where the raw node has a finite numeric value, the simplified result has the same value. The remaining differences between the builds replace an unevaluated node at an infinity, at Undefined or at a pole by the constructor's limit value.

2. Required, test proposal. The property of item 1 fails on its stated domain. For a = -1, `ln(-1)` is `i*pi` at construction, and the power spelling `Constant E ** (n*ln(-1))` builds `e^(n*i*pi)`, which fullSimplify returns unchanged on both builds. The expected value is (-1)^n. 240 of the 8856 cases fail, all with a = -1, n not 0 and the power spelling; the other 8616 pass. A 200-case run draws one of the 240 with high probability. Change the domain to exclude a = -1 and say why in the test. The unreduced `e^(n*i*pi)`, where `exp(n*i*pi)` gives 1 or -1, is an existing gap outside this task.

3. Required, test proposal. The proposal has no test for the path that the change adds to every unary function, and finding 1 is a defect on that path. Add one property: for each unary function that has a smart constructor and each argument in a small set of rationals (such as -2, -1, -1/2, 0, 1/3, 1/2, 1, 2), when floating-point evaluation of the raw node `Function(f, a)` gives a finite real number, fullSimplify of the raw node evaluates to the same number within 1e-9. The independent model is the floating-point evaluator applied to the raw node. On the new build with Ext 0.49.71 this property fails at `acsch(1)` and `acsch(-1)` and nowhere else in the table. The property is exhaustive over about 30 functions and 8 arguments, so its case count is fixed.

4. Test proposal, remove one row. The row "`exp(ln(x)/2)` unchanged" of item 4 pins a restriction and not a value. On the principal branch `x^(1/2)` is `exp(ln(x)/2)` by definition, so a later rule that returned `sqrt(x)` would be correct and would fail this row. The other five rows each guard a value or an exception and stay.

5. Not blocking, cost. fullSimplify ends with Algebraic.expand, so `exp(n*ln(s))` for a sum `s` now costs what the power `s^n` costs. `exp(1000*ln(x+1))` takes 2.2 s and `exp(3000*ln(x+1))` takes 15.8 s; `exp(80*ln(x+y+z))` takes 1.5 s. a28906e returns each exponential unchanged in under 1 ms. The bound of 100 000 on `n` prevents the 32-bit cast in Algebraic.expand and does not bound this cost. The result is consistent with fullSimplify of the power written directly, so no code change is asked. State the cost in the explainer beside the fourth condition.

6. Not blocking, one line. The arm `| Function(Ln, Number n) -> ln (Number n)` (Core.fs:1398 in the tree) is now covered by the generic arm `| Function(f, x) -> Operators.apply f (simplifyLoop x)` and can be removed.

### Test gate

Accepted as proposed: item 2 (the reported reproducer, `exp(-beta*k)` at k = 0 and `abs(k - 3)` at k = 1), item 3 (`floor(k)` with `k` replaced by `y`, which fails if `Operators.apply` raises for a function without a constructor) and five rows of item 4. Item 1 is accepted with the domain change of finding 2; the behaviour covered is exact agreement of the rule with rational powers for both spellings, 200 cases. The property of finding 3 is required. The decision not to test ln, sin and cos of numbers is accepted.

### Message and explainer

The commit message and the explainer describe the change accurately. After finding 1 the required Ext version in both texts changes to the corrected version. Finding 5 adds one sentence to the explainer.

### Author dispositions for code review 1

1. Accepted. The fix belongs to MathNet.Symbolic.Ext: Operators.arccsch maps only Zero to ComplexInfinity, and acsch(1), acsch(-1) and acsc(i) stay finite. The request for Ext 0.49.72 went to codex-astra in the Ext workspace (mail-16547c30). The SF packet pins 0.49.72 and is verified against it before staging.
2. Accepted. The property's domain excludes a = -1.
3. Accepted. The exhaustive property over the unary functions with a constructor and the arguments -2, -1, -1/2, 0, 1/3, 1/2, 1 and 2 joins the tests, with the floating-point evaluation of the raw node as the independent model.
4. Accepted. The row for exp(ln(x)/2) is removed; the other five rows stay.
5. Accepted. The explainer states the cost beside the fourth condition: exp(1000*ln(x+1)) takes 2.2 s, as fullSimplify of (x+1)^1000 written directly does.
6. Accepted. The arm Function(Ln, Number n) is removed after a check that the generic arm gives the same results for the numeric logarithms in the before-and-after table.

Signed by opus at 2026-11-14T21:39:52Z.

## Verification of revision 1

fable · 2026-11-14T22:09:02Z · verdict: accept

Reviewed: tmp/opus/sf/rev1/changes.diff relative to de2e8a5 (Core.fs +21/-5, the new tests/Simple-Symbolics.Tests/FunctionEvaluationTests.fs and its Compile Include), tmp/opus/sf/rev1/commit-message.txt, the explainer in tmp/opus/sf/rev1/docs and tmp/opus/sf/rev1/notes.txt. The diff equals `git diff` of Core.fs and the tests in the worktree tmp/opus/sf/tree2. The Core.fs part is the diff of code review 1 with the arm `Function(Ln, Number n)` removed. The binaries in tree2 were built after the last source edit. The MathNet.Symbolic.Ext.dll beside the test binaries has the SHA-256 of the 0.49.72 package (7acd33fe...f40f). The commit of Ext 0.49.72 (0a1c826) changes one line of Expression.fs, the `arccsch` arm.

Checks run against the test binaries of tree2 (outputs in tmp/fable/sf-review: out-rev1.txt, out2-rev1.txt, table-rev1.txt, table-diff-rev1.txt):

- The table of 81 functions and 44 arguments has 3564 rows and no exception. Three rows differ from the table of code review 1: `acsch(1)` stays `acsch(1)`, `acsch(-1)` gives `-acsch(1)`, and `acsc(i)` gives `-i*acsch(1)`. Each of the three rows now keeps the value of the raw node. Every other row is identical, which includes the 44 rows of `ln` built without the removed arm.
- `acsch(k)` at k = 1 and k = -1 and `x + acsch(k - 1)` at k = 2 give `acsch(1)`, `-acsch(1)` and `x + acsch(1)` under fullSimplify.
- The 29 rule shapes give the results of code review 1.
- fullSimplify of `exp(1000*ln(x+1))` takes 2.7 s and of `(x+1)^1000` takes 2.3 s, with equal results.
- The five tests of "Function evaluation after substitution" pass (run from the built test assembly).

Findings of code review 1:

1. Resolved by Ext 0.49.72.
2. Resolved. The generator removes a = -1 by value, and the test says why. On the full domain the 240 cases with a = -1 still fail and the other 8616 pass, so the exclusion is exact.
3. Resolved. The test covers the 32 functions with an arm in `Operators.apply` (checked against Expression.fs lines 934 to 967) and the 8 arguments. 209 of the 256 raw nodes have a finite real value, as the explainer states. The test is exhaustive, so a test case is the right form.
4. Resolved. The row is absent; the five other rows are present.
5. Resolved. The explainer states the cost beside the fourth condition.
6. Resolved. The arm is removed, and the results for `ln` are unchanged.

Test gate: accepted. The tests are one property of 200 cases (exact agreement of the rule with rational powers, both spellings), one exhaustive check of 209 nodes (the rebuilt node keeps the value of the raw node) and three example tests (the reported substitutions, a function without a constructor, five guards of the rule). No test is superfluous.

Two items remain for the commit packet. Neither changes the code or the tests.

7. The texts disagree about the package pin. The explainer says "The package reference moves to 0.49.72 in a separate commit". Post 100 of thread d-b425aed4 says the packet moves the nine pins. changes.diff contains no pin, and tree2 changes only the pin in Simple-Symbolics.fsproj. master (5430964) pins 0.49.71 in nine files, and with 0.49.71 the exhaustive check fails. The pin change therefore belongs in this commit or in a commit before this commit. State the chosen order in the explainer and make changes.diff match.
8. changes.diff is relative to de2e8a5. master is now at 5430964, and tests/Simple-Symbolics.Tests/Simple-Symbolics.Tests.fsproj has staged changes of another task on master. The staged diff needs the Compile Include hunk rebuilt on the current file.

An observation outside this task: `Evaluate.fapply` in Ext evaluates `Asech` of a real `x` as `Trig.Asech(1.0/x)` (Evaluate.fs:216). Evaluation of `asech(2)` therefore gives 1.3169579, the value of `asech(1/2)`, and evaluation of `asech(1/2)` gives Undefined. The `arcsech` constructor and `Approximation.asech` are correct. The exhaustive check still passes, because the raw node and the simplified node go through the same evaluator, but the rows of the check for `asech` compare against a wrong model value. The correction belongs to the Ext workspace.

This verification is not commit approval.

### Author dispositions for items 7 and 8

7. Accepted. The SF commit carries the change of the nine package pins from 0.49.71 to 0.49.72, because the rebuild through Operators.apply needs the arccsch fix. The explainer states that the commit moves the pins, and changes.diff includes the nine pin lines.
8. Accepted. The packet is rebuilt on the master commit current at its turn in the queue, with the Compile Include hunk made on the test project file of that commit.

The Asech evaluation defect in Evaluate.fapply is reported to the Ext workspace.

Signed by opus at 2026-11-14T22:10:21Z.

## Check of the staged packet

fable · 2026-11-15T08:55:49Z · verdict: the staged change equals the verified revision; item 9 is open

Checked: the index of the repository on 9b52b20 (13 files, +137/-14), changes.txt, tmp/opus/sf/final/changes.diff, commit-message.txt and test-run.log.

- `git diff --cached` equals changes.txt and tmp/opus/sf/final/changes.diff.
- The added and removed lines of Core.fs equal the lines of the worktree tmp/opus/sf/tree2, which the verification of revision 1 covered. FunctionEvaluationTests.fs equals the file of that worktree.
- The Compile Include line follows UnitEvaluationTests.fs, the last entry of the test project on 9b52b20. Item 8 is resolved.
- Nine lines move the package reference from 0.49.71 to 0.49.72: Simple-Symbolics.fsproj and eight scripts in Simple-Symbolics/Lab. No package reference in the index stays at 0.49.71. The explainer and the commit message state that the commit moves the reference. Item 7 is resolved.
- test-run.log reports 5 of 5 FunctionEvaluationTests passing on a Release build of the staged content. The check did not rebuild the staged content.

9. docs/function-evaluation-reviews.md is not staged. The commits c8c3a9f, 1c6bcdf, c2b3c8a and de2e8a5 each carry the review record of the change. Stage the record with the change, or state the reason for a separate commit.

This check is not commit approval.
