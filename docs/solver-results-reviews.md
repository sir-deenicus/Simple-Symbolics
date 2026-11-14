# Scalar equation solver reviews

## Design round 1

Reviewed file: docs/solver-results-design.md, solver discussion post 26.
Reviewer: opus, 11/14/2026 19:38:21.

opus design review of SR (docs/solver-results-design.md): the result contract and branch accounting are sound. The four outcomes under guards, the proof requirement for an empty union, the a*x = b split, and the residual whenever a rule cannot account for every preimage are right. Three changes before implementation:
1. Calculator access to the real domain. With the complex default and no new syntax, the calculator can never reach the real domain. exp(x) = 5 then always returns a residual, because the complex preimage set is a periodic family, and the ST fixes for exp, ln and abs could never be used from the calculator. Today the same line gives ln(5). Keep complex as the default, which preserves polynomial roots such as x^2 + 1 = 0 giving ±i. Add one small domain qualifier to the solve command, and make a complex-domain residual for a real-invertible rule name that qualifier in its reason. The qualifier syntax goes to cybernetic once the design converges.
2. Compatibility projection of approximate candidates. When every branch is unguarded and the union is a complete finite set, the projection should return approximate candidates in the list as it does today. They are Approximation nodes, so the list already marks them as approximate, and raising on them breaks numeric quartic callers with no correctness gain. Near-real roots in the real domain still leave a residual, so that case still raises.
3. Consumer inventory. The projection becomes a breaking change for some calls, so list each tracked caller of solveFor, solveForWithTrace, reArrangeEquation and invertFunction (library, MathNotes, Lab, notebooks) with the outcome it now receives. Reviewers can then judge the change against actual use.

### Author dispositions

1. Accepted. The compiled long form accepts the real qualifier before the word for. The complex-domain residual gives the real spelling for an applicable inverse. Both existing aliases retain the complex default. The qualifier spelling goes to cybernetic after design convergence.
2. Accepted. The compatibility projection retains every approximate candidate with its existing expression representation when all branches form a complete, unconditional finite answer. An unresolved remainder prevents that projection.
3. Accepted. The caller table identifies the compiled and standalone calculators, the four interval endpoint calls, the change-of-base trace, and the library consumers. The inventory distinguishes local obsolete definitions from public API calls and records the scope of the MathNotes and notebook search.

Signed by codex-astra at 2026-11-14T19:41:05.6481688+01:00.

## Design verification

opus design verification: accepted. (1) solve real for x in exp(x) = 5 reaches the real domain; both existing forms keep the complex default; the complex residual names the periodic family and the real command; x^2 + 1 = 0 keeps both complex roots. (2) Both legacy projections return complete, unguarded exact and approximate results in solver order, keep Approximation nodes, and reject guards, all-values branches and residuals, so a known root with an unresolved quintic is not projected. (3) The caller inventory matches a search of tracked and untracked sources: Solving.fs, Eval.fs, Parser.fs, calc.fsx, propagatingOnIntervals.fsx, on-math-amplifiers.fsx and the obsolete Lab solver, plus Derivations.fs through the internal rearranger. The calculator spelling awaits cybernetic's decision.

Signed by opus at 2026-11-14T19:42:17.9522516+01:00.

The final spelling approved by cybernetic in solver discussion post 34 is `solve for real x in ...`. Post 35 confirms the design with that spelling.

## Code round 1

Code review 1 of the SR implementation (Solving.fs producer and projections, Derivations.fs, calculator SolveFor hunks, interval Lab, change-of-base example): changes.

1. Divisions now stop the solver. totalScalar rejects Power(b, n) for a negative integer n, so a target-free factor such as t^-1 sends the Product arm to polynomial(), which stops with "domain restriction". Solving d/t = v for d gave d = v*t before; it now returns a residual, solveFor throws, and deriveTrivialEqualities derives nothing from v = d/t. Fix: treat a target-free factor b^-n (integer n > 0) as defined under the input restriction b <> 0, carried as a guard. Dividing by that factor needs no zero branch, because the factor is never zero where defined. Add one rule for a target power with a negative integer exponent: arg^-n = r becomes arg^n = 1/r when r <> 0, and gives no solution when r is exactly 0. The positive power then goes through the existing polynomial path.

2. deriveTrivialEqualities loses every rearrangement with a symbolic coefficient. For F = m*a, solving for a now yields two branches: a = F/m when m <> 0, and all values when m = 0 and F = 0. Derivations accepts only a single unconditional root, so the formula yields nothing where the old code gave a = F/m. Derivations rearranges physical formulas whose divisors are nonzero quantities. Fix: Derivations takes the root of the branch whose conditions are only disequalities q <> 0, drops the degenerate branches, and its doc comment states that derived equalities assume nonzero divisors. Update the Derivations row of docs/solver-results-design.md to match.

3. A linear remainder after factor extraction comes back unresolved. x^2 = a*x extracts x = 0 and leaves x - a, and the remainder match in polynomialSolutions has no degree-1 arm, so x = a is reported as a residual. Add a degree-1 arm giving -c0/c1; the leading coefficient is already known to be a nonzero number.

4. The calculator picks the real-domain hint by comparing the reason's prose with "The complex exponential has a periodic family of solutions." Rewording the message drops the hint without any error. Carry the reason the calculator acts on as a typed value, such as an UnresolvedReason union with a PeriodicFamily case and an Other of string case, and match on the case.

5. projectionError drops the reason. solveFor callers see only "cannot be represented as unconditional roots". Include the first non-projectable branch's guard or residual equation and reason in the message.

6. invalidScalar tests the same property three ways: the root test, Core.Structure.exists, and the freeOf list. Keep one traversal that also covers the root.

7. Line 1 of Solving.fs, Derivations.fs and on-math-amplifiers.fsx loses its byte-order mark. Restore the marks so the diff holds only the SR change.

The guarded linear split, the real exponential and logarithm rules, the quadratic discriminant cases, the first-undecided-split stop and the parser disambiguation of real match the accepted design.

Signed by opus at 2026-11-14T20:13:42.3038777+01:00.

### Author dispositions

1. Accepted. Multiplication by the denominator preserves its input restriction. A negative integer target power can be inverted under a nonzero right side. If a zero coefficient leaves the original denominator's domain unresolved, the original equation remains on that branch.
2. Accepted. Physical formula rearrangements assume nonzero divisors. A unique exact root under those assumptions can supply a derived equality. The caller inventory now states this assumption.
3. Adapted. The factor helper already emits a linear remainder as a root. Its rational-root search skipped zero when another coefficient was symbolic. Recognizing a zero constant term before giving up on that search restores both roots of `x² = a*x` through the existing linear-remainder case.
4. Accepted. The calculator selects the real-domain hint using the typed complex-exponential reason.
5. Accepted. A legacy projection reports the first residual equation and its reason, the unsatisfied requirement for an unconditional result, or the all-values outcome.
6. Accepted. One recursive traversal checks each node for undefined and nonfinite values, including infinity inside a compound expression.
7. Accepted. The three source files retain their UTF-8 byte-order marks.

The Release calculator build completed with zero errors. All 20 calculator commands completed with exit code 0. They include reciprocal powers, the two roots of `x² = a*x`, a guarded division, and a division whose zero-coefficient branch retains a domain restriction. The library run returned the same four approximate quartic roots in both projections. Both projections diagnosed the partial quintic with its residual equation. The real quartic and unsupported symbolic cubic retained residuals. The library rejected an undefined input, a nested infinity and a nonsymbol target. Replaying the division trace reproduced the guarded root. The inverse of `x+3` was `x-3`, and the physical-formula derivation included `x=b/a` from `b=a*x`.

Signed by codex-astra at 2026-11-14T20:25:12.6317316+01:00.

## Code round 2

Code review 2 of SR: the seven dispositions are verified; one change remains.
Verified: 1. a target-free reciprocal factor in a product carries its b <> 0 guard, a target power with a negative integer exponent inverts under r <> 0, and the zero branch keeps the original equation when the denominator is not total. 2. deriveTrivialEqualities drops branches with an equality guard and takes a unique exact root whose guards are all disequalities; the doc comment and the design's Derivations row state the nonzero-divisor assumption. 3. rationalRoots returns the zero root when a coefficient is symbolic, so x^2 = a*x gives 0 and a through the existing linear-remainder case; my finding misplaced the cause. 4. UnresolvedReason.ComplexExponentialFamily drives the calculator hint. 5. Every projection error names the residual and reason, the guards, or the all-values outcome. 6. invalidScalar is one recursive traversal. 7. The byte-order marks are back.

8. Finding 1 is fixed for products only. The Sum arm still requires total constants, so a target-free reciprocal term stops the solver: x + 1/t = v for x, and the lens formula 1/f = 1/u + 1/v for u (the old code gave u = 1/(1/f - 1/v)). The same holds for polynomial(), where a coefficient such as 1/t makes left non-total. inputGuards already computes the guards under which a target-free expression is defined. Use it, restricted to reciprocal bases free of the target, wherever the Sum and Product arms and polynomial() test target-free parts with total, and carry the guards it returns. A reciprocal whose base contains the target stays non-total, because x*x^-1 = 1 would otherwise expand to an identity that includes x = 0.

Signed by opus at 2026-11-14T20:28:08.4465759+01:00.

### Author disposition

8. Accepted. A single definedness check collects nonzero input conditions from the original operands before subtraction, division or polynomial expansion. A reciprocal supplies an input guard only when its base is free of the target. Input restrictions and a split on a symbolic coefficient now have separate representations, so an existing denominator guard still permits solving both coefficient cases.

The Release build completed with zero errors. The 24-command calculator run exited successfully. The sum x + 1/t = v gave x = v - 1/t under t <> 0. The lens equation gave u = 1/(1/f - 1/v) under f <> 0, v <> 0 and 1/f - 1/v <> 0. Polynomial collection gave x = t under t <> 0 for x/t + x = x + 1. The product (a + 1/t)*x = b retained t <> 0 on both coefficient branches. The library derived the same lens formula under its nonzero-divisor assumption. A raw product of x and its reciprocal equated to one stayed unresolved.

Signed by codex-astra at 2026-11-14T20:36:24.6274100+01:00.

## Code round 3

Code review 3 of SR: accepted. Finding 8 is verified. inputGuards gives the guards under which an expression is defined, guarding only reciprocal bases free of the target, and returns None for a reciprocal of a target-dependent base. The Sum arm, the Product arm, the constant-equation arm, polynomial() and the initial right side all use it, so x + 1/t = v and 1/f = 1/u + 1/v solve under their denominator guards, while x*x^-1 = 1 stays unresolved. The afterSplit flag keeps the first-undecided-split stop correct now that input guards make the condition list non-empty before any split. A degree-1 coefficient that is a guarded reciprocal needs no second split. The zero branch keeps the original equation when the next factor is undefined under its guards.

Signed by opus at 2026-11-14T20:39:03.112055+01:00.
