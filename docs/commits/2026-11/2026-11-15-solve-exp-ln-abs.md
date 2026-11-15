# Solve real equations in one exp, ln or abs term

`solveForChecked` now solves, in the real domain, an equation whose unknown occurs inside one application of exp, ln or abs, including when that application appears in several terms. For example, `a*exp(-t) + m*exp(-t) + 2*exp(-t) - a = M` now gives `t = -ln((M + a)/(a + m + 2))` with the conditions under which that root holds.

## What existed

`solveForChecked` returns a list of branches. Each branch has conditions and one outcome: an exact root, an approximate candidate, all values, or an unresolved equation with a reason. In the real domain the solver already inverted a single exponential or logarithm, so `exp(x) = 5` gave `x = ln(5)`. The solver had no rule for an absolute value. The solver also returned an equation unresolved when the unknown occurred in several terms that were not a polynomial in the unknown.

Two equations from KNOWN_ISSUES item 3 therefore stayed unresolved:

- `a*exp(-t) + m*exp(-t) + 2*exp(-t) - a = M`, solved for `t`. The three exponential terms were never collected. Package 0.9.9 returned the wrong root `t = M + a`.
- `-ln(|-x - y|) + ln(|-x - y0|) = t`, solved for `y`. The solver rejected the logarithm that does not contain `y`, and had no rule for the absolute value. Package 0.9.9 returned `exp(-(t - ln(|-x - y0|)))`, which drops `-x` and one of the two signs.

## The real absolute value

New: in the real domain, `|u| = r` is replaced by the two equations `u = r` and `u = -r`, and each is solved further. A negative number `r` gives no branch. A positive number or an exponential needs no condition. Any other `r` adds the condition `r >= 0` to both branches. `|t| = c` gives `t = c` and `t = -c`, both under `c >= 0`.

New: in the complex domain an equation that stops at a logarithm or an absolute value carries the reason `ComplexPreimage`, a new case of `UnresolvedReason`. The printed reason text is the same as before.

Corrected: the calculator prints a hint after a complex-domain result that the real domain can solve. The hint used to reprint the equation, and the printed equation can use syntax that the calculator does not read, such as `exp(-t)`. The hint is now `For real solutions, enter the same equation after "solve for real t in".`, with the unknown in place of `t`. The hint now also follows a `ComplexPreimage` result.

## The operand must be real

`|u| = r` has more solutions when `u` is not real. `t = 0` solves `|t + i| = 1`, and solves neither `t + i = 1` nor `t + i = -1`. The absolute-value rule therefore applies only when the form of `u` shows that `u` is real: numbers, symbols and real constants, combined by sums, products, integer powers and the functions exp, ln, abs, sin and cos. For any other operand the solver returns the absolute-value equation itself, unresolved.

Corrected: the existing real exponential rule had the same defect. `exp(t + 2*pi*i) = 5` has the real solution `t = ln(5)`, and the solver returned the unresolved equation `t + 2*pi*i = ln(5)`, which has no real solution. The exponential rule now makes the same check and returns `exp(t + 2*pi*i) = 5` unresolved.

## A logarithm without the unknown

New: a term `ln(v)` that does not contain the unknown is accepted, and adds the condition `v > 0` in the real domain or `v <> 0` in the complex domain. The second equation above now gives `y = -x - r` and `y = -x + r` with `r = exp(-(t - ln(|-x - y0|)))`, both under `|-x - y0| > 0`.

## Collecting terms over one function application

New: when the unknown occurs only inside one function application, the solver treats that application as the unknown. In the first equation above the application is `exp(-t)`, and the equation is linear in `exp(-t)`: `(a + m + 2)*exp(-t) = M + a`. The existing polynomial solver finds the value of `exp(-t)`, with the existing split on a coefficient that can be zero. The existing inverse rules then solve `exp(-t) = (M + a)/(a + m + 2)` for `t`. The real result is:

- `t = -ln((M + a)/(a + m + 2))` when `(M + a)/(a + m + 2) > 0` and `a + m + 2 <> 0`;
- all values of `t` when `M + a = 0` and `a + m + 2 = 0`.

The equation may have any degree in the function application, and applications may be nested. With `K = |(|t| - 4)^2|`, the equation `(K - 1)*(K - 4) = 0` gives the eight roots -6, -5, -3, -2, 2, 3, 5 and 6.

Only an exact value of the function application is inverted. When the polynomial solver has only numerical candidates, as for the complex solve of `exp(t)^4 + exp(t) + 1 = 0`, the result is the original equation, unresolved.

The linear case now distributes the sign of the constant term, so the root above prints `M + a` and not `-(-M - a)`. Linear roots of ordinary polynomial equations are written the same way.

## Still unresolved

Equations with two different function applications of the unknown, such as `exp(t)` with `exp(2*t)`, or `t` with `exp(t)`, stay unresolved. So do `2^t`, a logarithm of the unknown in several terms, and every exp, ln and abs in the complex domain. `docs/solver-explog-design.md` lists the limits and gives the termination and soundness arguments. `docs/solver-explog-reviews.md` holds the reviews.

## Checks

The Scalar solver test list passes all 13 tests. Seven are new.

- One property with 100 cases builds a polynomial in `exp(-t)` or `|t|` from one or two known rational values, and compares the real roots with a small float model: `-ln(r)` for a positive value `r` of `exp(-t)`, and `r` and `-r` for a non-negative value of `|t|`.
- Six examples cover the two equations above in both domains, `|t| = c`, the numerical-candidate case, the nested absolute values, and the two complex operands `|t + i| = 1` and `exp(t + 2*pi*i) = 5`.

The Release calculator solved `solve for real t in p*exp(0-t) + q*exp(0-t) + 2*exp(0-t) - p = r` and `solve for real y in ln(x0 - y0) - ln(x0 - y) = t`. Without `real`, both commands printed the new hint, and each equation entered after the prefix that the hint names gave the real result. The calculator has no syntax for an absolute value, so the second equation above is checked by the tests only.
