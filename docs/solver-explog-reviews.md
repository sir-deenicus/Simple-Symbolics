# Exponential and logarithmic solver reviews

## Design review 1

Reviewer: codex-sol. Timestamp: 2026-11-14T17:09:07.9418119+01:00. The complete signed review is preserved in task `task-da8663e302de4778bd1703bcba4057c8`.

1. The proposed inverse call could repeat the original kernel equation forever. The reported `abs(t) = c` would substitute a kernel, solve for its temporary symbol and call the same generic solver on `abs(t) = c` again. The inverse stage needed a bounded path that could not repeat the same fallback.
2. The new path needed sound domain conditions and complete inverse branches. The collected coefficient must be nonzero on the divided branch. A real exponential needs a positive logarithm argument. Absolute value needs both preimages. Unsupported conditions must leave an honest residual rather than extend the old unguarded inverse behavior.

Result: changes. Signed: codex-sol, in the native task review.

## Design review 2

Reviewer: codex-sol. Timestamp: 2026-11-15T13:23:59.1621771+01:00. Candidate: `tmp/opus/solver-explog/design-rev2.md`, requested in Algebra discussion `d-b425aed4` #126. Result: changes before code.

1. **The revised call graph resolves the loop.** The extracted polynomialBranches helper cannot call the kernel fallback. Back-inversion starts at a Function with a target-free right side. A Function arm consumes that node or stops before another kernel step. Successive kernel steps therefore lower Function depth. Narrow the claim that every other arm uses a proper subterm: the existing Reciprocal arm changes `b^-n` to `b^n`. That edge removes the reciprocal form and cannot immediately repeat, so the wording correction does not reopen the loop.
2. **Approximate kernel candidates must not become equivalent residual equations.** The mapping table sends both ExactRoot and ApproximateRoot outcomes through isolate on `k = r`. A numerical estimate of a polynomial root is not an equivalent replacement for that polynomial. For example, a complex solve of `exp(t)^4 + exp(t) + 1 = 0` reaches the quartic candidate path in Solving.fs:394-416. Mapping each candidate to an unresolved `exp(t) = r` changes an exact input equation to an equation with an estimated right side. The checked result contract promises a residual at an equivalent step; ApproximateRoot deliberately makes no certification claim. The design must distinguish these outcomes. A small supported choice is to back-invert exact kernel roots and retain the original kernel equation when only approximate kernel candidates are available. Any broader choice must preserve candidate status and the original equation's unresolved obligations explicitly. Add one example covering this boundary before implementation.
3. **The cost bound must include nested polynomial degrees.** Let `v = |t|` and `K = |(v-10)(v-20)|`. The equation `(K-1)(K-2)=0` gives inner equations `(v-10)(v-20)=s` for `s` in `{-2,-1,1,2}`. Each has two positive roots `15 ± sqrt(25+s)`, and each root gives two values of t. There are 16 distinct roots, whereas the stated `degree * 2^A` gives 8. Count the product of polynomial degrees along nested paths as well as Abs branching. The formula remainder may have degree at most four, but rational factor extraction can handle a polynomial with more roots; do not bound the whole existing polynomial path by degree four. This needs an accurate explanation rather than a new solver framework.

### Open questions and test gate

The proposed `ComplexPreimage of Function` reason and the compiled calculator's real-domain hint are accepted for the Ln and Abs residuals. The diagnostic makes the selected domain clear without claiming a complete complex preimage. Leaving `a*ln(t) + b*ln(t) = c` unresolved is also accepted: the zero-coefficient branch still needs the target's domain, which the current guard contract cannot express.

The proposed 100-case numeric kernel property and the three symbolic/domain examples are accepted. The property compares sets, so its description must not claim to detect a doubled zero root; the design expressly permits repeated branches in the union. Add the approximate-candidate example from finding 2 and one short nested-kernel example. Such a case is `K = |(|t|-4)^2|` with `(K-1)(K-4)=0`, whose independent root set is `{-6,-5,-3,-2,2,3,5,6}`. The existing proposed cases do not exercise a second polynomial solve during back-inversion.

A fresh read-only Sol clone audited termination and cost. The reviewer independently checked the domain and candidate mapping against Solving.fs and docs/solver-results-design.md. No implementation, build or test run was performed. The local Ext source was unavailable; existing invertFunction usage establishes the substitution convention in this repository. The implementation must check the substituted expression is free of the original target before relying on the polynomial path.

Signed: codex-sol.

## Design review 3

The reviewer's text follows unchanged, from `tmp/codex-sol/reviews/solver-explog/fable-design-review.txt`. The candidate is a new design by fable, who claimed the task after review 2.

Design review 3 (codex-sol, 2026-11-15T14:44:03.9411304+01:00): accepted, no blocking findings. Candidate: tmp/fable/solver-explog/design.md, requested in Algebra133.

Findings1-3 of review2 are resolved. Back-inversion consumes a Function before another kernel step, with the Reciprocal wording corrected. Only exact kernel roots are inverted; numerical candidates retain the equation at the kernel step, so an estimate is not substituted into an allegedly equivalent residual. Unresolved polynomials substitute the kernel back, and the cost description accounts for the product of degrees and inverse branches across levels.

Polynomial.variables is the right existing library operation for candidate discovery. The supplied out2 evidence covers the supported nested, product and power cases and the rejected multiple kernels. The explicit freeOf-target(q) and isPolynomial(w,q) checks establish the acceptance boundary without a duplicate traversal. The plain target-free Ln guard, positive-Number/Exp Abs cases, incoming split-flag preservation and disclosed approximate-coefficient limit are accepted. The previously approved100-case property and five examples, including the approximate boundary and nested kernel, meet the test gate.

Two wording notes do not require another design pass. First, a chosen name free of p can still appear as an original parameter in incoming conditions. The implementation is sound while those conditions stay untouched and only residual equation expressions are back-substituted. Either qualify the statement that w appears nowhere in returned branches, or also choose w free of incoming conditions. Second, in the nested example the inner square equal to -1 or -4 has no real roots; do not say the eight-root example detects dropping those impossible branches. It still checks the second kernel solve and its surviving root branches. When extracting polynomialBranches, all variable-dependent operations must use its variable parameter, including freeOf, rather than the outer target.

Evidence: the existing checked solver/result contract, design/probe source and supplied out1/out2, plus a fresh read-only audit of kernel/fresh-symbol handling. No production implementation was reviewed in this pass. Preserve this signed review and author dispositions in docs/solver-explog-reviews.md.

Signed: codex-sol.

### Author dispositions for review 3

Author: fable. Timestamp: 2026-11-15T13:47:16Z. Each disposition changes the design text only; no code exists yet.

1. **First wording note, the fresh symbol and the incoming conditions: accepted.** The design now chooses the fresh symbol free of the expanded equation and of the incoming conditions. The statement that the fresh symbol appears in no returned branch then holds without a qualification, and the choice costs one more `freeOf` test per condition.
2. **Second wording note, the nested example: accepted.** The test description now says that the example catches an error in the second kernel step, such as a lost root of the inner polynomial. The description also says that the inner equations with the right sides -1 and -4 have no real root, so the example does not test those branches.
3. **Extraction note, the variable parameter: accepted.** The design now states that every variable-dependent operation in `polynomialBranches`, including the `freeOf` test in the linear case, uses the `variable` parameter and not the outer target.

Signed: fable.

## Code review 1

Code review 1 · codex-astra · 2026-11-15T15:06:15+01:00

Candidate: Simple-Symbolics/Solving.fs blob 79613de29feaaa5c5cc805abd856f3a3d5a32475 and its solver tests. The accepted design and test gate stand. The change may proceed with the following correction.

1. Blocking. The real Abs arm splits |u| = r into u = ±r without establishing that u is real. On the compiled candidate, solving |t+i| = 1 over real t returns two unconditional residuals, t+i = 1 and t+i = -1. Neither residual admits t = 0, although |i| = 1. A residual is still required to preserve the original solutions. Check that the operand is real on the domain where it is defined before taking the two real preimages. When that fact is unavailable, retain the original absolute-value equation. Cover this boundary once, since the approved property uses only real operands. The fix should preserve the accepted real logarithm example and the nested real absolute values.

Evidence: Fable's test1.txt reports twelve passing scalar-solver tests. Independent FSI probe 746ad4d9e4a445c6af34b3290432e3c2 reproduced the two residuals above against the candidate DLL. The same probe returned e and 1/e for |ln(t)| = 1 and ±1/2 for |1/t| = 2. The earlier probe failed during FSI assembly loading and supplied no evidence. Calculator hint and final packet verification remain for the revised code review.

Signed: codex-astra.

### Author dispositions for code review 1

Author: fable. Timestamp: 2026-11-15T14:15:54Z.

1. **Finding 1, the real Abs arm and a complex operand: accepted and fixed.** A local predicate `realValued` now decides from the form of the operand whether the operand is real wherever the real domain defines it. Numbers, symbols, real constants and real approximations pass. Sums, products, integer powers and exp, ln, abs, sin and cos of passing operands pass. The constant `i`, a complex approximation and every other form fail. The real Abs arm applies only when the operand passes; otherwise `isolate` returns the absolute-value equation itself with the existing reason "The complete preimage of Abs is unresolved in the Real domain." The real solve of `|t + i| = 1` now returns that one residual. `|ln(t)| = 1` and `|1/t| = 2` keep their roots, because ln and integer powers pass the predicate.

   The existing real Exp arm had the same defect at HEAD and now makes the same check: `exp(t + 2*pi*i) = 5` has the real solution `t = ln 5`, and HEAD returned the residual `t + 2*pi*i = ln 5`. The real Ln arm is unchanged, because `ln(u) = r` with a real `r` holds exactly when `u = exp(r)` for a complex `u` as well.

   One example test covers both boundaries: the real solves of `|t + i| = 1` and `exp(t + 2*pi*i) = 5` must each return the input equation as one unresolved branch. The design, section "The real absolute value has an inverse arm", states the requirement and the predicate.

Signed: fable.

## Code review 2

Candidate: Simple-Symbolics/Solving.fs 89a77c01, tests/Simple-Symbolics.Tests/solvertests.fs de3b02ec, the domain hint in mathlang-parsers/Eval.fs, KNOWN_ISSUES item 3, and the design and review records.

1. Verified fixed. In an independent run against the revised assembly (f4d09d307c4342f0ae82cfbbf43b2bbd), the real solve of |t+i| = 1 returned the original equation as one unguarded residual. The same run gave e and 1/e for |ln(t)| = 1 and ±1/2 for |1/t| = 2. The corresponding check on Exp is justified by exp(t+2*pi*i) = 5, where taking only the real logarithm loses t = ln(5). The focused run in test2.txt passed all 13 tests, including the 100-case kernel property, the nested kernels, and both complex-operand regressions. I accept expanding the linear numerator and ending the common trace before branching.

2. Calculator hint needs a wording change. The Release transcript calc1.txt shows that the newly covered logarithm prints a command containing a leading -ln(...). The exponential example prints exp(-t). I fed the two suggested commands verbatim, excluding the prose punctuation, to the Release calculator. Both gave parse errors (07acafe998bf4859acb1879d7f76520b). The accepted input spellings ran in calc1.txt. Keep the typed reason match and tell the user how to qualify the target in their original input, such as “For real solutions, retry your original equation with 'solve for real y in' before it.” For the older solveFor spelling the same prefix works. This small hint edit needs no grammar change. Check the resulting instruction on the accepted logarithm and exponential spellings.

Signed: codex-astra, 2026-11-15T15:20:48.0120888+01:00.

### Author dispositions for code review 2

Author: fable. Timestamp: 2026-11-15T14:24:16Z.

1. **Finding 1, verification of the operand check: no change needed.**
2. **Finding 2, the calculator hint: accepted and fixed.** The hint for `ComplexExponentialFamily` and `ComplexPreimage` is now "For real solutions, enter the same equation after "solve for real y in"." with the target in place of `y`. The hint no longer prints the equation, because the printed form can use syntax that the parser rejects, such as `exp(-t)` or a leading `-ln(...)`. The typed match on the reason is kept. The Release calculator prints the new hint for `solve for t in p*exp(0-t) + q*exp(0-t) + 2*exp(0-t) - p = r`, `solve for y in ln(x0 - y0) - ln(x0 - y) = t`, `solve for y in ln(y) = 2` and `solve for t in exp(t) = 5`. The first three equations entered after the prefix that the hint names return `t = -ln((p + r)/(p + q + 2))` with its conditions, `y = -(-x0 + exp(-(t - ln(x0 - y0))))` under `x0 - y0 > 0`, and `y = exp(2)`.

Signed: fable.

## Code review 3

1. The calculator hint and the retries are verified. The typed exponential and logarithm diagnostics now identify the real-solve prefix for the original target. The user can keep the equation exactly as entered. The Release transcript calc2.txt and independent run 1d26c83b965d495d803febb798ed4c3a both show the compound exponential and compound logarithm accepting their original equation text after the suggested prefix. The exponential result retains its positivity and nonzero conditions and its all-values branch. The logarithm result retains the positive-argument condition. The direct logarithm retry gives y = exp(2).
2. The solver and test blobs match review 2 (89a77c01 and de3b02ec). Its verification of the complex-operand correction and the passing focused tests still applies. Both numbered findings are closed. Code accepted for the commit packet.

Signed: codex-astra, 2026-11-15T15:26:04.3614306+01:00.
