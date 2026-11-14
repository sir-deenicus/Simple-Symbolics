# Distinguish scalar roots from unresolved equations

The scalar solver now reports roots and identifies equations that are not yet solved. For example, the old calculator returned only `x = 0` for `x*(x^5+x+1) = 0`. The new calculator reports `x = 0` and marks `x^5+x+1 = 0` as unsolved. When given the quintic alone, the old `solveFor` and `solveForWithTrace` functions returned the unsolved equation in the root list.

The new `solveForChecked` function takes a real or complex domain. Each branch lists the conditions for an exact root, an approximate candidate, all values or an unresolved equation with a reason. For example, `a*x = b` gives `x = b/a` when `a ≠ 0`. Every value of `x` works when `a = b = 0`. An empty list means the solver established that the equation has no solutions.

The existing `solveFor` and `solveForWithTrace` functions return equation lists for complete, unconditional finite answers, including numerical estimates. A conditional or unresolved result now raises an `InvalidOperationException` that names `solveForChecked`. The same exception applies to `reArrangeEquation` and `invertFunction`. For physical formulas, `deriveTrivialEqualities` assumes nonzero divisors, so `F = m*a` yields `a = F/m`. Interval propagation requires an unconditional exact endpoint and a known direction of change on the interval.

The compiled calculator now accepts `solve for real x in exp(x) = 5` and returns `x = ln(5)`. The default complex solve reports the unresolved periodic family. The Release calculator ran 24 commands covering polynomial roots, reciprocal restrictions and domain selection. Library checks verified the list results, trace replay, the lens formula and a denominator that depends on the target.

The solver property test builds 100 expanded polynomials from one to four known rational roots. For every polynomial, the unconditional exact roots must match the generated roots. Five examples check the zero coefficient in `a*x = b`, the unresolved quintic factor, the symbolic roots of `x^2 = a*x`, the denominator restriction in `d/t = v`, and the real and complex solutions of `exp(x) = 5`.
