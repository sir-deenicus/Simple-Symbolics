# Solving equations in exp, ln and abs: collection over one kernel

Task task-da8663e302de4778bd1703bcba4057c8, KNOWN_ISSUES item 3. Author: fable. The solver is `solveForCheckedWithTrace` in `Simple-Symbolics/Solving.fs` at 89a52b8. The result contract is `docs/solver-results-design.md`. HEAD below means the solver at 89a52b8; the HEAD results quoted were probed against the Release build of that commit. The reviews are in `docs/solver-explog-reviews.md`.

## The two inputs and the intended results

Input 1 is `a*exp(-t) + m*exp(-t) + 2*exp(-t) - a = M`, solved for `t`. HEAD subtracts `-a` and then returns the equation unresolved with the reason "Several target-dependent terms remain.", because the three terms are never collected over `exp(-t)`.

| Domain | Conditions | Outcome |
| --- | --- | --- |
| Real | `(M + a)/(a + m + 2) > 0` and `a + m + 2 <> 0` | exact root `t = -ln((M + a)/(a + m + 2))` |
| Real | `M + a = 0` and `a + m + 2 = 0` | all values |
| Complex | `a + m + 2 <> 0` | unresolved `exp(-t) = (M + a)/(a + m + 2)`, reason `ComplexExponentialFamily` |
| Complex | `M + a = 0` and `a + m + 2 = 0` | all values |

Input 2 is `-ln(|-x - y|) + ln(|-x - y0|) = t`, solved for `y`. HEAD returns the equation unresolved with the reason "The equation contains a domain restriction or unsupported operation.", because `inputGuards` rejects the target-free term `ln(|-x - y0|)`.

| Domain | Conditions | Outcome |
| --- | --- | --- |
| Real | `|-x - y0| > 0` | exact root `y = -x - r` |
| Real | `|-x - y0| > 0` | exact root `y = -x + r` |
| Complex | `|-x - y0| <> 0` | unresolved `ln(|-x - y|) = -(t - ln(|-x - y0|))`, reason `ComplexPreimage Ln` |

Here `r = exp(-(t - ln(|-x - y0|)))`. The solver does not simplify `r` or the conditions.

## Changes

The change is about 60 lines in `Solving.fs` and one match in `mathlang-parsers/Eval.fs`. No public signature changes. `UnresolvedReason` gains one case.

### 1. A target-free logarithm contributes a guard

`inputGuards` accepts `Function (Ln, Number n)` for positive `n` and rejects every other logarithm. A new arm accepts `Function (Ln, arg)` when `arg` is free of the target and is not a Number. The arm first checks `arg` with `inputGuards`, then adds the guard `arg > 0` in the real domain or `arg <> 0` in the complex domain. The guard is added once, as `nonzeroGuard` adds a divisor guard once. A numeric argument keeps the HEAD decision. A logarithm whose argument contains the target is still rejected, so the equation is still returned unresolved at that point.

Input 2 needs only this arm and change 2. The existing Sum, Product and Ln arms then reach `|-x - y| = r`.

A second effect: `z*ln(b) = ln(a)` solved for `z`, which HEAD returns unresolved, becomes `z = ln(a)/ln(b)` under `ln(b) <> 0`, `b > 0` and `a > 0`, with the existing all-values branch for `ln(b) = 0`.

### 2. The real absolute value has an inverse arm

`isolate` gains an arm for `Function (Abs, u) = r` in the real domain when the right side is defined and the operand `u` is real.

The operand must be real because `|u| = r` has further solutions for a complex `u`. For example, `t = 0` solves `|t + i| = 1` and solves neither `t + i = 1` nor `t + i = -1`. A local predicate `realValued` decides the question from the form of `u`: numbers, symbols, real constants and real approximations are real, and sums, products, integer powers and the functions exp, ln, abs, sin and cos of real operands are real wherever the real domain defines them. The constant `i`, a complex approximation and every other form fail the predicate. When the predicate fails, the arm does not apply and `isolate` returns the absolute-value equation itself as the residual, with the existing reason "The complete preimage of Abs is unresolved in the Real domain."

The existing real Exp arm has the same requirement and now makes the same check. `exp(t + 2*pi*i) = 5` has the real solution `t = ln 5`, and HEAD returned the residual `t + 2*pi*i = ln 5`, which has no real solution. The real Ln arm needs no check, because `ln(u) = r` with a real `r` holds exactly when `u = exp(r)` for a complex `u` as well.

| Right side `r` | Branches |
| --- | --- |
| negative Number | none |
| zero | the branches of `u = 0` |
| positive Number, or `Function (Exp, _)` | `u = r` and `u = -r` |
| anything else | `u = r` and `u = -r`, both under the added guard `r >= 0` |

Each branch continues through `isolate` with the unchanged split flag. The real exponential is positive, so an exponential right side needs no guard; input 2 produces such a right side. `Expression.isCertainlyPositive` (Numbers.fs) is not used for this decision, because that function does not recognise `exp` and returns true for `|x|` and for even powers, which can be zero. When `r = 0` holds under a symbolic guard the two branches name the same root; the result is a union, so the repetition is harmless.

The returned trace ends before the Abs step in every row of the table, as the trace of the symbolic-divisor split ends before the split.

### 3. Terms are collected over one function kernel

The body of `polynomial ()` after its guard check moves into a local function `polynomialBranches conditions variable p`, which returns branches for a polynomial `p` in `variable`: the linear case with its coefficient split, and `polynomialSolutions` otherwise. `polynomial ()` calls `polynomialBranches conditions target p` where the body stood. One line differs from HEAD: the linear case computes the right side as `Algebraic.expand (-c0)` where HEAD had `-c0`, with `c0` the constant coefficient. On input 1 the unexpanded negation leaves `-(-M - a)` in the root and in the conditions. The coefficients of an expanded polynomial are expanded, so the added call only distributes the sign. The same line serves the target polynomial, so linear roots at HEAD that printed a negated sum now print the sum with the signs distributed. Every operation in `polynomialBranches` that depends on the variable, including the `freeOf` test in the linear case, uses the `variable` parameter and not the outer target.

Where `polynomial ()` now returns "Several target-dependent terms remain.", the kernel step runs first:

1. `p` is `Algebraic.expand (left - right)`, as today. The kernels of `p` are the members of `Polynomial.variables p` that contain the target. `Polynomial.variables` (MathNet.Symbolics) returns the generalized variables of an expanded expression: the subexpressions reached through sums, products and positive integer powers. On input 1 the generalized variables are `M`, `a`, `exp(-t)` and `m`, and the only kernel is `exp(-t)`.
2. The step applies only when there is exactly one kernel `k` and `k` is a `Function` node. Otherwise the HEAD residual is returned.
3. A fresh symbol `w` is chosen as `invertFunction` chooses one: the first `FreshVar` name that is free of `p` and of the incoming conditions and differs from the target. `q` is `Structure.substitute k w p`. The step continues only if `q` is free of the target and is a polynomial in `w`. On input 1, `q = a*w + m*w + 2*w - M - a`.
4. `polynomialBranches conditions w q` solves for `w`. Each branch is then mapped back:

| Outcome for `w` under conditions `C'` | Branches returned |
| --- | --- |
| exact root `r` | the branches of `isolate` on `k = r` under `C'`, with the right side defined |
| approximate candidate | unresolved `left = right` under `C'`, with a reason that names the kernel and says that only numerical candidates are available |
| all values | all values under `C'` |
| unresolved `e = 0` with a reason | unresolved `e[w := k] = 0` under `C'`, with the same reason |

Identical branches produced from several approximate candidates are returned once. The symbol `w` appears in no returned branch: a root `r` and the conditions are built from the coefficients of `q`, which are free of `w`.

An exact root that carries a condition absent from the incoming conditions came from the symbolic-coefficient split. `isolate` is called for that root with the split flag set, so a later symbolic divisor returns the existing residual "A further conditional rearrangement is required." instead of a second split (contract item 3).

Only exact roots are inverted. An inverse arm chooses branches and guards from the sign of the right side, and an unresolved equation claims equivalence with the input; an approximate candidate supports neither. For example, the complex solve of `exp(t)^4 + exp(t) + 1 = 0` gets four numerical candidates for `w` from the quartic formula, and the result is the one residual `exp(t)^4 + exp(t) = -1`.

The trace ends at the kernel step. The steps after the kernel step differ between kernel roots.

Logarithm kernels do not reach the kernel step, because `inputGuards` rejects a logarithm of the target before `p` is built. `a*ln(t) + b*ln(t) = c` therefore stays unresolved: the zero-coefficient branch would be "all values with `t > 0`", and a condition cannot yet mention the target.

### 4. Complex residuals at ln and abs carry a typed reason

`UnresolvedReason` gains `ComplexPreimage of Function`. In the complex domain `isolate` returns this reason at an Ln or Abs node, where HEAD returns `Other` with the text "The complete preimage of Ln is unresolved in the Complex domain." The printed text is unchanged. `Eval.fs` prints a hint for `ComplexExponentialFamily | ComplexPreimage _`, because the real domain has an inverse arm for all three functions. The hint is "For real solutions, enter the same equation after "solve for real t in"." with the target in place of `t`. The hint does not print the equation, because the printed form can use syntax that the parser rejects, such as `exp(-t)`. Sin and Cos residuals keep `Other` in both domains.

One case replacing `ComplexExponentialFamily` would also work. The existing case is kept because the case is public and a test matches on the case.

## Termination

Let F(e) be the largest number of `Function` nodes on a path from the root of `e` to an occurrence of the target.

- `polynomialBranches` does not call `isolate` and contains no kernel step.
- The kernel step calls `isolate` only on `k = r`, where `k` is a `Function` node that is a subexpression of `p` and `r` is free of the target. `Algebraic.expand` adds no `Function` node above the target, so F(k) <= F(left).
- `isolate` on `k = r` matches a function arm at once. The arm either returns a residual or continues with the argument `u` of `k`, and F(u) = F(k) - 1.
- The other arms of `isolate` do not raise F. The Sum and Product arms keep a part of the left side. The Reciprocal arm replaces `b^-n` by `b^n`; that step is not a step to a subexpression, but the result is not a reciprocal, so the step cannot repeat.

Between two kernel steps on one path F falls by at least one, so a path holds at most F(left) kernel steps. Between kernel steps `isolate` terminates as at HEAD. The equation `|t| = c` goes to the Abs arm and never to the kernel step.

## Soundness

| Step | Why the result is equivalent |
| --- | --- |
| Ln guard | A target-free `ln(arg)` is defined exactly when `arg > 0` (real) or `arg <> 0` (complex principal value). |
| Abs arm | For real `u` and `r`: `|u| = r` holds exactly when `r >= 0` and `u = r` or `u = -r`. `realValued` establishes that `u` is real; the input guards establish that `r` is real. |
| Exp arm | For real `u` and `r`: `exp(u) = r` holds exactly when `r > 0` and `u = ln(r)`. `realValued` establishes that `u` is real. |
| Kernel substitution | The target occurs in `p` only inside `k`, so `p = 0` holds for `t` exactly when `q = 0` holds for `w = k(t)`. |
| Exact root | The contract makes an exact root defined and free of the target under the branch conditions, so `k = r` is a well-formed equation with a defined right side. |
| All values for `w` | `inputGuards` accepted both sides, and accepts the target only under sums, products, non-negative integer powers and the total functions exp, abs, sin and cos. Both sides are therefore defined for every target value, and every target value solves the equation under the branch conditions. |
| Unresolved in `w` | `e[w := k] = 0` is the part of `q(k) = 0` that the exact roots do not cover. |
| Approximate candidate | `left = right` is the input equation at an equivalent step. Solutions already covered by exact roots are covered twice, which a union permits. |

## Existing code considered

- `Polynomial.variables` (MathNet.Symbolics) finds the kernels; no new traversal is written.
- `Structure.substitute`, `Structure.freeOf`, `Polynomial.isPolynomial` (MathNet.Symbolic.Ext) and `FreshVar` (Core.fs) build `q`, following `invertFunction`.
- The polynomial solving is the existing code, reached through `polynomialBranches`. The inversion is the existing `isolate`.
- MathNet.Symbolics polynomial functions accept a generalized variable, and `Polynomial.coefficients (exp(-t)) p` returns `-M - a` and `a + m + 2`. Solving directly in `k` would save the fresh symbol. The substitution is kept because `rationalLinearFactors`, `quadraticSolve` and the cubic and quartic formulas have only been used with a symbol as the variable.
- No external library is needed. FLINT was declined for this library (Central Coordination Board #159).

## Cost

`n` is the node count of the expanded equation. The kernel scan and the two substitutions are O(n). Solving for `w` costs what the existing polynomial path costs.

A level is one function node consumed on the way to the target. Level i solves a polynomial of degree d_i in the kernel (d_i = 1 when the direct arms reach the function) and inverts each root through b_i branches, where b_i is 2 for Abs and 1 for Exp and Ln. The innermost polynomial in the target has degree d_0. The number of root branches is at most d_0 times the product of d_i * b_i over the levels, and each symbolic split adds one all-values branch. `rationalLinearFactors` extracts rational roots at any degree, so d_i is not limited to 4.

For example, with `v = |t|` and `K = |(v - 10)*(v - 20)|`, the equation `(K - 1)*(K - 2) = 0` has levels with d = 2, b = 2 twice, and the bound is 16. The equation has 16 distinct real roots, so the bound is reached and no cap is proposed. Each branch costs one `isolate` pass, O(n).

## Still unresolved

- Several kernels: `exp(t)` with `exp(2*t)` or `exp(-t)`; `t` with `exp(t)`; a product such as `exp(t)*exp(-t)`.
- Kernels that are not function nodes: `2^t`, `sqrt(exp(t))`, a reciprocal of a kernel.
- A logarithm of the target in several terms, such as `a*ln(t) + b*ln(t) = c`.
- Every complex-domain exp, ln and abs, and sin and cos in both domains. The kernel step still reduces `sin(t)^2 = 1/4` to the two residuals `sin(t) = 1/2` and `sin(t) = -1/2`.
- A real-domain exp or abs whose operand is not known to be real, such as `|t + i| = 1` or `|sqrt(t) - 1| = 2`. The equation is returned unresolved at that function.
- Real-domain kernel polynomials that need certification (cubic, quartic) or have a symbolic discriminant.
- A symbolic divisor after the kernel's coefficient split, such as `(b + c)*exp(a*t) = d`.
- Kernel equations whose coefficients hold `Approximation` nodes, such as `a*exp(-t) + 1.5*exp(-t) = 3.0` built through the F# API. `root` classifies the kernel root as an approximate candidate, so the equation stays unresolved. The mathlang parser reads decimal literals as exact rationals, so calculator input is not affected.

The legacy `solveFor` projects complex-domain results, so `solveFor` still raises the diagnostic that names `solveForChecked` for both inputs.

KNOWN_ISSUES item 3 is rewritten to list these limits in place of the two inputs.

## Tests

The tests go in `tests/Simple-Symbolics.Tests/solvertests.fs`, beside the existing solver property.

- Property, 100 cases. Choose a kernel `K` from `exp(-t)` and `|t|`, a nonzero rational `c`, and one or two distinct rationals `r_i` from a small range that includes 0 and negative values. Solve `Algebraic.expand (c * Π (K - r_i)) = 0` for `t` in the real domain. Every branch must be an unconditional exact root, and the set of root values, compared as floats to 1e-9, must equal the model set. For `exp(-t)` the model is `{-ln r_i : r_i > 0}`. For `|t|` the model is `{r_i, -r_i : r_i >= 0}`. Two `r_i` force the kernel step; one `r_i` uses the direct arms. Defects caught: a substitution that loses a term, a root read from the constant terms alone (version 0.9.9 returned `t = M + a` for input 1), a logarithm of a nonpositive kernel root, a single abs branch, a lost zero root.
- Example, input 1 in both domains, with the branches in the first table. Catches a missing coefficient split or positivity guard, which the numeric property cannot generate, and a wrong complex residual.
- Example, input 2 in both domains, with the branches in the second table. Catches a missing logarithm guard, a missing Abs arm and the `ComplexPreimage Ln` reason.
- Example, `|t| = c` in the real domain: `t = c` and `t = -c`, both under `c >= 0`. Catches a missing symbolic guard.
- Example, complex `exp(t)^4 + exp(t) + 1 = 0`: one unresolved branch whose equation is equivalent to the input, and no branch of the form `exp(t) = estimate`. Catches inversion of approximate kernel candidates.
- Example, nested kernels: with `K = |(|t| - 4)^2|`, the real solve of `(K - 1)*(K - 4) = 0` gives the root set `{-6, -5, -3, -2, 2, 3, 5, 6}`. Catches an error in a second kernel step during inversion, such as a lost root of the inner polynomial. The inner equations with the right sides `-1` and `-4` have no real root, so the example does not test those branches.

- Example, complex operands in the real domain: `|t + i| = 1` and `exp(t + 2*pi*i) = 5` each return the input equation as one unresolved branch. Catches an inverse arm applied to an operand that is not real, which loses the solutions `t = 0` and `t = ln 5`. The property uses real operands only.

The Release calculator has no syntax for an absolute value, does not parse `exp(-t)`, and rejects input 1 as written because the calculator reads `m` as the metre. The calculator check therefore runs input 1 as `solve for real t in p*exp(0-t) + q*exp(0-t) + 2*exp(0-t) - p = r`, and a logarithm equation `solve for real y in ln(x0 - y0) - ln(x0 - y) = t`, each also without `real` to check the hint.
