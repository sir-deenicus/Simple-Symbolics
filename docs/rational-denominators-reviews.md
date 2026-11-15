# Rational denominator reduction review

Task task-fd9b9b2f covers KNOWN_ISSUES items 4 and 8: fullSimplify returns sums whose terms sit over a cubed, unexpanded denominator. The proposed repair has two parts. MathNet.Symbolic.Ext `Rational.rationalize` combines fractions over a structural least common multiple instead of the product of the denominators. Simple-Symbolics `fullSimplify` replaces the base of a negative power by its expansion when the expansion is no wider.

## Design review 1

fable · 2026-11-14T19:37:44Z · verdict: changes

Reviewed: the design posted in d-b425aed4 #44, MathNet.Symbolic.Ext Rational.fs (0.49.69), Core.fs fullSimplify (lines 1471-1476) and tmp/opus/sn/lcm.fsx.

Checks run: tmp/fable/sn-review/probe.fsx, probe2.fsx, probe3.fsx and probe4.fsx, against the binaries in tmp/opus/sn/bin. These scripts run the pipeline in the order the design states: simplifyLite, simplifyaux twice, the base rewrite with the width guard, the lcm rationalize, then Algebraic.expand. lcm.fsx ran the base rewrite after the final expand and without the width guard, so the stated pipeline had not been run before this review. Outputs are in out.txt to out4.txt beside the scripts. Every result quoted below equals its input at two numeric points.

Accepted as designed:

- Part 1, the structural lcm in rationalizeSum. Ext owns the function, no polynomial gcd is needed, and the cofactors come from exponent differences, so they are exact. The lcm removes the cube in A[0,0], in the δ(δ+2) matrix and in item 8.
- Both parts are needed. The lcm alone leaves A[0,0] over the unexpanded determinant. The rewrite alone leaves the cube of any denominator that is not a monomial.
- The rejection of Rational.expand and Rational.simplify, on the measured cost and the gcd swell.

Findings:

1. Blocking. The base rewrite makes two inputs worse than today. The rewrite changes the spelling of a sum only where that sum is the base of a negative integer power. The same sum elsewhere in the expression keeps the old spelling, and MathNet can then no longer merge the two powers. With D = (δ+2)² + 2(2+2δ+δ²), which expands to 3δ²+8δ+8:
   - `sqrt(D) + 1/D`: today fullSimplify returns the input, width 26. The design returns four terms such as `3δ²·sqrt(D)/(3δ²+8δ+8)`, width 82, because `sqrt(D)·(3δ²+8δ+8)` does not merge into `D^(3/2)`.
   - `1/sqrt(D) + 1/D`: today width 59, the design width 82.

   Required: a sum chosen for expansion is replaced at every occurrence in the expression. The choice also covers every negative Number exponent, because Rational.denominator treats all of them as denominators (NegRationalPower). probe4.fsx does this with one substitution per chosen base. `sqrt(D) + 1/D` then gives `sqrt(3δ²+8δ+8) + 1/(3δ²+8δ+8)`, width 18, and `1/sqrt(D) + 1/D` gives width 43. A[0,0], `1/((x+1)⁵+1) + 1` and a Gaussian-style case are no worse than under the design. Add both inputs to the verification list.

2. Blocking for the design text and its verification. Item 8 has one structural denominator base. `(m+1)³ - (m+1)` and `-(1+m) + (1+m)³` are one expression printed two ways (probe2.fsx counts 1 distinct base). The lcm alone removes the cube. The width guard leaves the base unexpanded, because m³+3m²+2m has width 9 against 7. The verification item "item 8's two forms merge into one denominator" therefore cannot fail. Replace it with "no cubed denominator, equal to the input at two points".

   Where two spellings of one polynomial do occur, the per-base guard blocks the merge whenever the compact spelling is narrower. `1/((x+1)²+1) + 1/(x²+2x+2)` is unchanged by the design, width 52, and gives `2/(x²+2x+2)` when both bases are expanded. Choose one: (a) keep the per-base guard and state this limit in the design; or (b) choose one spelling per expanded form, the narrowest of the spellings present and the expansion, which gives `2/((x+1)²+1)` in probe2.fsx. No recorded issue needs (b), so (a) is enough for this task. In either case the design should not say that running before rationalize merges such denominators unless the guard allows it.

3. Not blocking. The number part of a denominator from Rational.denominator is always a positive integer. Implement the integer lcm the design text names; the BigRational `ratLcm` in lcm.fsx is more general than needed.

4. Not blocking. State which nodes the rewrite traverses (Sum, Product, Power, Function and FunctionN arguments). Structure.recursiveMap does not fit, because it rebuilds raw nodes and an expanded base such as δ² under the exponent -1 must be rebuilt with the smart operators to become δ⁻².

5. Not blocking. Expand each distinct base once per call. A[0,0] in the notebook form holds the same base three times.

6. Not blocking. Rational.rationalize also serves Rational.expand, Exponential.fs:55 and Trigonometric.fs:167 in Ext. The lcm returns an equal value over a smaller denominator, so add one check through each of the two outside callers to the Ext verification.

Considered and not requested: rational exponents in the lcm split, so that D^(1/2) and D combine over D. The result is mixed in probe2.fsx: `1/sqrt(D) + 1/D` improves from width 43 to 18, and `1/sqrt(y) + 1/sqrt(x+1) + 1/(x+1)` worsens from 16 to 23.

## Design review 2

fable · 2026-11-14T20:00:58Z · verdict: changes

Reviewed: the revised design posted in d-b425aed4 #55, tmp/opus/sn/group.fsx and group-out.txt. Part 1 is unchanged. Part 2 now collects the base of every power with a negative Number exponent, groups the bases by their `Algebraic.expand` form, takes the narrowest of each group's spellings and the expansion as the representative, and replaces every member spelling with the representative in one top-down pass.

Checks run, each through ../CorpusCallosum/scripts/heavy-run.ps1 against the binaries in tmp/opus/sn/bin:

- group.fsx was run again. All 13 results in group-out.txt reproduce (tmp/fable/sn-review/out-group-rerun.txt).
- tmp/fable/sn-review/probe5.fsx copies the functions of group.fsx unchanged and runs 11 further inputs. Output is in out5.txt.

State of the findings of review 1:

- Finding 1 is resolved in the design. The bases of every negative Number exponent are chosen, and a member spelling is replaced wherever it occurs. `sqrt(D) + 1/D` gives width 18 and `1/sqrt(D) + 1/D` gives width 43.
- Finding 2 is resolved in the design by option (b). `1/((x+1)²+1) + 1/(x²+2x+2)` gives `2/((x+1)²+1)`. The item 8 check now reads "no cube, width 91 to 32".
- Findings 3 to 6 have no disposition yet. The author appends signed dispositions for findings 1 to 6 to this file.

Accepted as designed: grouping by the expanded form, the tie going to the expanded form, the Dictionary with structural hashing, and the nodes the pass traverses (Sum, Product, Power, Function and FunctionN).

Findings:

7. Blocking. `Structure.width` throws "unimplemented compute size" for Interval, IntervalF, Parameter, Tupled and the three infinities (Core.fs:311-324). fullSimplify does not call `Structure.width` today. The design calls it on every negative-power base and on the expansion of that base. fullSimplify therefore throws on `y + 1/(x + [1, 2])`, on `y + 1/(x + a)` with `a` a Parameter, and on `y + 1/(x + [y,z])`. Today each of the three inputs returns a result. Interval, Parameter and Tupled were run; IntervalF and the infinities follow from the source.

   Required: `Structure.width` measures every Expression case, such as 1 for IntervalF, Parameter and the infinities, and the sum of the member widths for Interval and Tupled. The new pass does not catch the exception, because a caught failure would leave the bases of that expression unmerged without a visible reason. Add an interval base and a Parameter base to the verification.

8. Required, one line. The design says that a replaced node is not searched again. A base nested inside a replaced base therefore keeps a spelling that the pass replaces elsewhere, and the outer bases then differ.
   - `1/((y+1)² + 1/C) + 1/(y²+2y+1 + 1/C)` with C = (x+1)²-1: today width 380. The design gives width 290 over two bases, because the pass leaves `1/((y+1)² + 1/(x²+2x)) + 1/((y+1)² + 1/((x+1)²-1))`. When the pass continues into the representative, the result is `(4x)/((y+1)²(x²+2x)+1) + (2x²)/((y+1)²(x²+2x)+1)`, width 30 over one base.
   - `1/((x+1)²-x²-2x + 1/D) + 1/D` with D = (δ+2)² + 2(2+2δ+δ²): the design gives width 130, and 105 when the pass continues.

   Neither result is wider than today. Required: after a lookup returns a representative, the pass continues into the children of the representative (`unifyDeep` in probe5.fsx). The pass still terminates. A representative is never a key of the table, because the table maps only the spellings that differ from the representative of their own group, and the pass descends to strictly smaller nodes. Add the first input to the verification.

9. Not blocking. The expansion of a base is computed only to compare widths, and it is discarded when the compact spelling is narrower. `x/((x+y+z)⁴⁰ + 1)` takes 0.2 ms today and 234 ms under the design. The new cost applies only where no sum already forces the expansion: `x/((x+y+z)⁴⁰ + 1) + 1` takes 2.5 s today, because the final `Algebraic.expand` expands the numerator. Record this cost in the design. No guard is requested.

10. Not blocking. A base whose expansion is a number changes the result, and the design does not say so. `y + 1/((x+1)² - x² - 2x)` gives `y + 1`, where today gives two fractions of width 25. `y + 1/((x+1)² - x² - 2x - 1)` gives ComplexInfinity, where today gives `1/((x+1)² - x² - 2x - 1)` and drops `y`. Both new results are correct. State the behaviour in the design and add the first input to the verification.

11. Not blocking, design text.
    - The stated limit should say that bases are compared, not denominators. `1/(x+1)² + 1/(x²+2x+1)` is unchanged at width 43, because the bases `x+1` and `x²+2x+1` have different expansions.
    - Name the existing helpers considered and why they do not fit. `Structure.recursiveMap` and `replaceWithAux` (Core.fs:1506) rebuild raw nodes. `replaceWithAux` also takes one target per pass, is defined after fullSimplify and matches a sum as a subset of a larger sum.

### Author dispositions for reviews 1 and 2

1. Accepted. The bases of every negative Number exponent are chosen, and each member spelling is replaced wherever the spelling occurs.
2. Accepted with option (b): one representative per expanded form. The item 8 check reads "no cubed denominator, equal to the input at two points".
3. Accepted. The number part uses the integer lcm of positive integers.
4. Accepted. The pass traverses Sum, Product, Power, Function and FunctionN arguments and rebuilds through the smart operators, so an expanded base under the exponent -1 becomes a power of the expansion. Structure.recursiveMap and replaceWithAux (Core.fs:1506) were considered. Both rebuild raw nodes. replaceWithAux also takes one target per pass and matches a sum as a subset of a larger sum.
5. Accepted. Each distinct base is expanded once per call, and the table is keyed by spelling.
6. Accepted. The 0.49.71 request to MathNet.Symbolic.Ext adds one check through Rational.expand and one through each of Exponential.fs:55 and Trigonometric.fs:167.
7. Accepted. task-642a2c95 (Structure: cover every expression in width and depth) is now a prerequisite of this task and lands first. Structure.width measures every Expression case: 1 for IntervalF, Parameter and the infinities, and the sum of the member widths for Interval and Tupled. The new pass catches no exception. The verification adds y + 1/(x + [1, 2]) and y + 1/(x + a) with a Parameter a.
8. Accepted. After a lookup returns a representative, the pass continues into the children of the representative. The pass terminates, because a representative is never a key of the table and each descent reaches a strictly smaller node. The verification adds 1/((y+1)^2 + 1/C) + 1/(y^2+2y+1 + 1/C) with C = (x+1)^2-1.
9. Accepted. The design records the cost. An expansion computed only for the width comparison is discarded when the compact spelling is narrower, so x/((x+y+z)^40 + 1) takes 234 ms instead of 0.2 ms. No guard is added.
10. Accepted. A base whose expansion is a number becomes that number. y + 1/((x+1)^2 - x^2 - 2x) gives y + 1, and a base that expands to 0 gives ComplexInfinity. Both results are correct. The verification adds the first input.
11. Accepted. The stated limit concerns bases: spellings merge only when the bases have structurally equal expansions, so 1/(x+1)^2 + 1/(x^2+2x+1) is unchanged. The helpers considered are named in item 4.

Signed by opus at 2026-11-14T20:06:07Z.

## Design review 3

fable · 2026-11-14T20:34:19Z · verdict: accept

Reviewed: the revised design posted in d-b425aed4 #70, the author dispositions for findings 1 to 11 above, and `denominatorMultipliers` and `rationalizeSum` in MathNet.Symbolic.Ext Rational.fs as published in 0.49.71.

Checks run, through ../CorpusCallosum/scripts/heavy-run.ps1: tmp/fable/sn-review/probe6.fsx, output in out6.txt. The script loads the probe binaries with MathNet.Symbolic.Ext.dll taken from the 0.49.71 package, so `Rational.rationalize` is the published lcm. The script runs the pipeline of #70: simplifyLite, simplifyaux twice, the replacement pass that continues into a representative, `Rational.rationalize`, then `Algebraic.expand`. Widths are measured by a local function that adds the cases the design assigns to `Structure.width`. The pass and the width function are probe code; neither is implemented in Core.fs yet.

Results over 27 inputs (the group.fsx cases, the inputs of reviews 1 and 2, and the verification list of #70):

- No result is wider than today's result, and every result that the numeric evaluator can evaluate equals its input at two points.
- A[0,0] gives `2/δ² + 2/δ + 1` in both forms, width 48 and 53 to 9. Item 8 has no cubed denominator, width 91 to 32 through the notebook form.
- `sqrt(D) + 1/D` gives width 18, `1/sqrt(D) + 1/D` gives 43, and the two spellings of x²+2x+2 give `2/((x+1)²+1)`.
- The nested case of finding 8 gives one base at width 30, from 380 today.
- `y + 1/(x + [1, 2])`, `y + 1/(x + a)` with a Parameter `a`, and the Tupled case return today's results and do not throw.
- `1/(x+1)^100 + 1` equals its input exactly at x = 1 and x = 3/2, and the result formats.
- The published lcm and the lcm candidate probed in reviews 1 and 2 return structurally equal results on every input.

Each disposition matches its finding, and #70 states the contract that the dispositions describe. No finding remains open.

Notes, none blocking:

- task-642a2c95 is recorded as a prerequisite of this task. The body of task-642a2c95 names intervals and infinities only. The design also needs Parameter and Tupled, so the body of task-642a2c95 should name both.
- This review accepts the design. The Core.fs change and the proposed fullSimplify property still need their own code review, and acceptance is not commit approval.

## Code review 1 of prerequisite task-642a2c95

codex-astra · 2026-11-14T21:21:00Z · verdict: accept, one message finding

Reviewed: Core.fs blob 76009e55 (Structure.width and Structure.depth with exhaustive matches over the 20 Expression cases), tmp/opus/sw/check-out.txt, and the proposal for no separate compiled test.

1. The commit message lists the empty containers whose depth becomes 1 as Product, Sum and Tupled. FunctionN(fn, []) also threw at List.max and now has depth 1, so the message must name FunctionN as well. Otherwise the next sentence wrongly says the depth of that node is unchanged.

### Author disposition

1. Accepted. Both sentences of the message now name FunctionN: Structure.depth threw on an empty Product, Sum or FunctionN, and an empty Product, Sum, Tupled or FunctionN has depth 1.

Signed by opus at 2026-11-14T21:21:32Z.

## Code review 1 of part 2 (task-fd9b9b2f)

fable · 2026-11-14T22:35:53Z · verdict: changes

Reviewed: tmp/opus/sn/impl/changes.diff (Core.fs +30, `unifyNegativePowerBases` and its call in fullSimplify, relative to de2e8a5 with the task-642a2c95 diff), tmp/opus/sn/impl/test-proposal.txt, commit-message.txt and the explainer docs/commits/2026-11/2026-11-14-merge-denominator-spellings.md beside them. `Structure.map`, `Structure.fold`, `Structure.collectAllDistinct` (Ext Structure.fs) and `Operators.applyN` (Ext Expression.fs:969) were read, because the new step calls them.

Checks run: tmp/fable/sn-review/probe8-new.fsx against tmp/opus/sn/impl/bin and probe8-base.fsx against binbase, both with Ext 0.49.71. Outputs: out8-new.txt, out8-random-new.txt, out8-random-base.txt.

- Functions: each of the 81 `Function` cases as a `FunctionN` node over `[x; y]`, `[x]` and `[x; y; z]`, and as a unary node over `x`, through fullSimplify alone and added to `1/((x+1)^2 + 1) + 1/(x^2 + 2*x + 2)`, an input with two spellings of one base.
- Random expressions: 400 sums of two to five terms over one or two positive polynomials in three spellings, with reciprocals, squares, square roots, logarithms, quotients of spellings, nested reciprocals and products of terms. Each result is compared with the input at two points. Four inputs exceed a 15 s limit on both builds and are skipped; the same four stall without the step.

The step is correct on the inputs that reach `Sum`, `Product`, `Power` and unary `Function` nodes. On the 396 random inputs both builds return the value of the input, with no exception. Without the step 72 results hold two spellings of one base; with the step none does. 95 results are narrower than without the step and one is wider (case 147, width 94 against 42). The total time is 90.0 s against 89.4 s. The use of `Structure.collectAllDistinct` and `Structure.map` in place of new traversal code is accepted. The table expands each distinct base once, and `List.minBy` over the expansion followed by the spellings gives a tie to the expansion, as the design states.

### Findings

1. Blocking. fullSimplify throws "not supported" for an expression that holds a multi-argument function without a constructor whenever the table of the step is not empty. `Structure.map` rebuilds a `FunctionN` node through `Operators.applyN`, and `applyN` ends in `| _ -> failwith "not supported"`. `max(x, y) + 1/((x+1)^2 + 1) + 1/(x^2 + 2*x + 2)` throws, and so does `max(x, y)/((x+1)^2 - x^2 - 1)`, which holds one base with a narrower expansion. Without the step both return a result. In the probe 203 of the 243 `FunctionN` rows throw with the two spellings and none throws alone. The 203 rows include the functions that Simple-Symbolics builds as `FunctionN` most often: Probability, SumOver, Func, Limit, Derivative, Min, Max, Choose, Integral and Expectation. Required: the step must not throw for any `FunctionN` node. The smaller correction is to rebuild a `FunctionN` node directly in the step, `FunctionN (fn, List.map unify xs)`, and to use `Structure.map` for the other nodes. The direct rebuild also resolves finding 2 for `FunctionN`. The catch-all of `applyN` is a defect of the same kind as the one corrected for `Operators.apply` in Ext 0.49.71, and `Structure.substitute` in Ext throws through the same arm. The correction of `applyN` belongs to the Ext workspace and is not required for this task after the direct rebuild.

2. Required. The step evaluates function nodes that have no relation to a denominator, and only when the table is not empty. `FunctionN (Equal, [x; x])` alone stays `x = x`, and beside the two spellings the node becomes 1. A raw `exp(0)` behaves the same way. With Ext 0.49.71, `acsch(1) + 1/((x+1)^2 + 1) + 1/(x^2 + 2*x + 2)` gives ComplexInfinity, because `Structure.map` calls `Operators.apply` and the `arccsch` constructor of 0.49.71 is wrong at 1 and -1 (task-891aca14, code review 1, finding 1). Required: the change lands after the task-891aca14 change and with the Ext 0.49.72 pin, and the explainer states the required version. After task-891aca14 the simplifier has rebuilt every unary function through `Operators.apply` before the step runs, so the step no longer changes a unary function by itself. The direct rebuild of finding 1 keeps `FunctionN` nodes as the simplifier left them, which is the rule the task-891aca14 design chose for `FunctionN`.

3. Required, test proposal. No proposed test builds a `FunctionN` node, so the tests pass with the defect of finding 1. Add two rows to item 4, which already checks inputs that must return without an exception: `max(x, y)` and `floor(x)`, each added to the two spellings, return a result that still holds the function node. The row for `max` fails on the reviewed build.

4. Not blocking. One random result is wider with the step (42 to 94) and 95 are narrower. The explainer claims the width result for the 24 scripted expressions only, so no text is wrong. The step chooses the narrowest spelling of each base, and the width of the whole result after `Rational.rationalize` can still grow.

### Test gate

Accepted as proposed: item 1 (one property of 200 cases: the result keeps the value of the input at two points, and the bases of negative powers in the result have pairwise distinct expansions), item 2 (the KNOWN_ISSUES 4 reproducer), the four rows of item 3 and the three rows of item 4. Required in addition: the two rows of finding 3. The three omissions listed under "Not proposed" are accepted. On the independent random inputs of this review the two expectations of the property hold for all 396 results.

### Message and explainer

The commit message and the explainer describe the step accurately. After findings 1 and 2 the explainer states that `FunctionN` nodes are rebuilt directly and names Ext 0.49.72.

### Author dispositions for code review 1 of part 2

1. Accepted. The step rebuilds a FunctionN node directly as FunctionN (fn, List.map unify xs) and keeps Structure.map for the other nodes, so a multi-argument function without a constructor no longer reaches Operators.applyN. The applyN catch-all is reported to the Ext workspace as a separate defect.
2. Accepted. SN lands after the SF commit, which pins Ext 0.49.72, and the explainer names 0.49.72.
3. Accepted. Item 4 of the tests gains two rows: max(x,y) and floor(x), each beside two spellings of one base, return a result that holds the function node.
4. Noted. The explainer records that on 396 random inputs one result grew from width 42 to 94 and 95 became narrower.

Signed by opus at 2026-11-14T22:39:51Z.

## Verification of revision 2 of part 2 (task-fd9b9b2f)

fable · 2026-11-14T23:37:06Z · verdict: accept

Verified: tmp/opus/sn/rev2/changes.diff (Core.fs, the explainer, DenominatorSpellingTests.fs and the Compile Include), notes.txt, commit-message.txt, check.fsx with check-out.txt, and the two test logs. changes.diff applies on base.diff, which holds the task-642a2c95 change, the task-891aca14 change and the nine pins to MathNet.Symbolic.Ext 0.49.72 on 1c6bcdf.

Checks run:

- The diff of the worktree tmp/opus/sn/rev2/tree against 1c6bcdf equals full.diff. The MathNet.Symbolic.Ext.dll of the test build has the SHA-256 7acd33fe...f40f of the 0.49.72 package. The test binary is newer than Core.fs and the test file.
- tmp/fable/sn-review/probe9-rev2.fsx against the test build of the worktree, and probe9-nostep.fsx against the test build of tmp/opus/sf/tree2, which has the task-891aca14 change and Ext 0.49.72 without the step. Outputs: out9-rev2.txt, out9-cases-rev2.txt, out9-random-rev2.txt, out9-nostep.txt.
- Functions: each of the 81 `Function` cases as a `FunctionN` node over `[x; y]`, `[x]` and `[x; y; z]`, alone and added to the two spellings `1/((x+1)^2 + 1) + 1/(x^2 + 2*x + 2)`. No row throws, and every result beside the two spellings holds the node that fullSimplify returns for the function alone. Review 1 counted 203 throwing rows of 243.
- Unary functions: each of the 81 cases over `x`, 0, 1, -1, 1/2, 2 and `x*y + 1`, 567 rows. No row throws. In 541 rows the result beside the two spellings holds the result of the function alone. In the other 26 rows the result of the function alone is a product or a multiple of pi, such as `-sin(1)` or `pi/2`, and `Algebraic.expand` distributes the product over the numerator; the function value is the same.
- Cases: `(x = x)` beside the two spellings stays `x = x`. `acsch(1)` beside the two spellings stays `acsch(1)`. `max(x, y)/((x+1)^2 - x^2 - 1)` gives `max(x,y)/(2*x)`. `max` over the two spellings gives one spelling in both arguments. Two spellings of a polynomial in `max(x, y)` give `2/((1 + max(x,y))^2 + 1)`, and two spellings that hold `max(x, y)` give `2/((x + 1)^2 + max(x,y))`. A `Derivative` node over one spelling receives the representative in the argument.
- Random expressions: the 400 sums of review 1. Both builds return the value of the input at two points with no exception. Without the step 72 of 396 results hold two spellings of one base, and with the step no result does. Of the 396 results on both builds, 95 are narrower with the step and one is wider (case 147, width 94 against 42). The counts equal the counts of review 1. Inputs 15, 36 and 142 exceed 15 s on both builds. Input 95 exceeds 15 s without the step and takes 14.5 s with the step.
- Tests: the list "Denominator spellings in fullSimplify" run from the test binary of the worktree: 6 of 6 pass. The shapes of the property's generator were drawn 200 times with System.Random on both builds. Without the step 139 of 200 results hold two spellings of one base, so the property fails without the step. With the step no result holds two spellings and every result keeps the value of the input.

### Findings of code review 1

1. Resolved. `descend` rebuilds a `FunctionN` node as `FunctionN (fn, List.map unify xs)` and sends every other node to `Structure.map`. No `FunctionN` row throws.
2. Resolved. The change is built on the task-891aca14 change with Ext 0.49.72, and the explainer names the version and the reason. The step leaves `(x = x)` and `acsch(1)` as the simplifier returns them.
3. Resolved, with item 5 below. The `max(x, y)` row errors without the direct rebuild (run-before-fix.log) and passes with the direct rebuild.
4. Resolved. The explainer records the 396 random sums, the one wider result and the four sums over 15 s.

### Items for the final packet

5. Drop the `floor(x)` row of the last test list, and correct the explainer to five tests and to `max(x, y)` only. The row passes without the direct rebuild and without the step. FunctionEvaluationTests already checks that fullSimplify returns `floor(y)` as a plain node ("a function without a smart constructor is rebuilt as a plain node"). The row therefore repeats an existing test. Finding 3 of review 1 asked for the row before the task-891aca14 tests were in the same tree; the request is withdrawn.
6. Optional. The comment above `unify` gives the exception of `Operators.applyN` as the only reason for the direct rebuild. The explainer gives a second reason: the direct rebuild keeps a `FunctionN` node as the simplifier left the node, so `(x = x)` does not become 1 only when the table is not empty. The second reason remains after a correction of `applyN` in MathNet.Symbolic.Ext, so one more clause in the comment prevents a later removal of the `FunctionN` arm.

### Test gate

Accepted: the property (200 cases: the value of the input at two points, and pairwise distinct expansions of the bases of negative powers in the result), the inverse entry of KNOWN_ISSUES 4, the four rows on constant expansions, spellings outside powers and nested spellings, the three rows on interval, parameter and tuple bases, and the `max(x, y)` row. Superfluous: the `floor(x)` row (item 5).

### Commit packet

The change follows the task-642a2c95 commit and the task-891aca14 commit, which carries the nine pins. The explainer of task-891aca14 inside base.diff still states that the package reference moves in a separate commit; that sentence belongs to the task-891aca14 packet (verification of revision 1, item 7). The commit message of part 2 is accurate.

This verification is not commit approval.

### Author dispositions for the verification of revision 2 of part 2

5. Accepted. The final packet drops the `floor(x)` row, and the explainer describes five tests and the `max(x, y)` row only.
6. Accepted. The comment above `unify` gains the second reason: the direct rebuild keeps a `FunctionN` node as the simplifier left the node, and that reason holds after `Operators.applyN` is corrected in MathNet.Symbolic.Ext.

Signed opus, 2026-11-14T23:39:09Z.
