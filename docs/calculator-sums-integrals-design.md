# Calculator sums and integrals

A calculator user sums or integrates a function, and the function's parameter is the bound variable:

```
sum(1, 10, k -> k^2)            385
sum(1, n, k -> k^2)             n*(n + 1)*(2*n + 1)/6
square(t) = t^2
sum(1, 3, square)               14
integrate(0, 1, x -> x^2)       1/3
integrate(x, x^2)               x^3/3
cube <- integrate(t, square)    a function; cube(3) gives 9
```

`sum(lo, hi, f)` and `integrate(a, b, f)` take the bounds first and the function last, and `integrate(x, e)` takes the variable first, as `D(x, e)` does. A partial therefore fixes the setting and a pipe supplies the data: `square |> sum(1, 3)` is 14, and `x^2 |> integrate(x)` is x^3/3.

The bound variable is a lambda parameter, so the existing structures supply the binding. A lambda parameter already shadows an assigned name of the same spelling, and `substitute` already renames a lambda parameter that a replacement would capture. The formula conversion that D, simplify and compose use already turns a function into a scalar body over a fresh, untypeable symbol. Sum and integrate add no syntax, no expression case and no substitution or dependency rule. The planned examples in mathlang-parsers/functions-design.md, such as `sum(k^2, k, 1, 10)`, become these calls.

## Commitments

1. **The function operand is any unary function.** It can be a lambda, a named one-parameter function, a partial with one argument left, or a formula from D, simplify or compose. The conversion requires a dimensionless scalar body, as it does for D. A scalar where a function is required is the error `sum needs a function of the index, such as k -> k^2`, and similarly for a definite integral.
2. **The bounds read the outer scope.** With `k <- 5`, `sum(1, 3, k -> k)` is 6, and `sum(1, k, j -> j)` is 15.
3. **An indefinite integral works as D does.** `integrate(x, e)` keeps x free in the result, so an assigned x is the error `x is assigned; write open x to use x as a variable again`. On an expression the result is an expression, and on an equation each side is integrated. On a function the result is a function. The variable selects the function's own parameter when it names that parameter and a free symbol otherwise, by D's rule.
4. **A result is exact, held, or an error.** The calculator applies no rule whose conditions it cannot check. A sum without a closed form under the rules below is written out when its integer bounds are at most 10,000 terms apart, is the term-limit error when they are further apart, and stays held when a bound is symbolic. An integral without a closed form under the rules below stays held.
5. **Values are dimensionless.** The unit evaluator reports `sum: unit-bearing arguments are not supported`, as it does for simplify.

## Sums

`sum(lo, hi, f)` evaluates the bounds as scalars and converts f to a formula with parameter p and body b. A numeric bound must be an integer, otherwise the error is `sum bounds must be integers`. A lower bound above the upper bound gives the empty sum, 0. The evaluation then tries these steps in order:

| Bounds | Step | Result |
|---|---|---|
| finite, numeric or symbolic | closed form, described below | the closed form when every summand has one |
| integers, at most 10,000 terms | unroll `summation p lo hi b` with `Expression.simplify` | the exact value |
| integers, more than 10,000 terms | none | error `sum of N terms exceeds the 10000-term limit and has no closed form` |
| symbolic or infinite | none | held |

The closed form reuses the Summation module in the order of Simple-Symbolics/MathNotes/Calculus/limits.fsx. The calculator expands b, splits the sum over its summands with `expandSummation`, pulls out factors free of p with `extractSumConstants`, and applies `simplifySums` to each summand's sum. The closed form is the result only when every summand's sum closes. Otherwise the whole sum goes to the next row of the table, so `sum(1, 100000, k -> k + k^4)` is the term-limit error and `sum(1, n, k -> k + k^4)` is held whole. A symbolic upper bound n is taken to be an integer of at least lo - 1, the usual reading of a sum with symbolic bounds.

`simplifySums` needs guards before the calculator can rely on it:

- The arithmetic arms match `Product [d; k]` and `Sum [a; Product [d; k]]` without checking that a and d are free of k, so `sum(1, 3, k -> k*sin(k))` would use the arithmetic-series formula with d = sin(k). Those arms gain `not (containsVar var _)` for a and d.
- The geometric arms match `Power(r, k)` and `a * r^k` without checking r or a. `sum(0, 3, k -> k^k)` would give `(1 - k^4)/(1 - k)` instead of 33, and `sum(0, 3, k -> k*2^k)` would take a = k instead of giving 34. Those arms gain `not (containsVar var _)` for r and a.
- The geometric quotient divides by 1 - r. It applies only when r is a number other than 1. A ratio of exactly 1 never reaches the arm, because `1^k` simplifies to 1, a constant summand. A symbolic ratio, such as `ratio^k`, has no closed form, because ratio may be 1, so `sum(0, 3, k -> ratio^k)` unrolls to `1 + ratio + ratio^2 + ratio^3`.
- An infinite bound never reaches `simplifySums`, because the geometric closed form converges only for |r| < 1.

Unrolling has a term limit because Core's `Expression.simplify` unrolls a sum or a product with numeric bounds without one. `sum(1, 10^9, k -> k^4)` would exhaust memory before the time limit could stop the worker. The limit therefore belongs in the one arm of `Expression.simplify` that handles both SumOver and ProductOver. That arm unrolls a sum or a product only when the bounds are integers at most 10,000 terms apart. Otherwise the arm keeps the SumOver or ProductOver node held with its simplified bounds. A product over 1..10,001 therefore stays held, as a sum over the same range does. A held sum or product whose bounds later become numeric, through substitution or `?`, then meets the same limit. Core.fs exposes the limit as `Expression.unrollTermLimit` and the test as `Expression.unrollsRange`. The Core guard and the calculator use one condition: integer bounds with an inclusive count hi - lo + 1 above 10,000. The calculator reports the term-limit error only under that condition. A held sum with numeric bounds within the limit is the time-limit fallback and is returned held.

A held result names its bound variable with the lambda's written parameter, such as k, when that name is not free in the body. Otherwise it keeps the internal name.

## Integrals

`integrate(x, e)` on an expression returns `Integration.evalIntegral (integral x e)`: a closed form, or a result whose unintegrated parts stay held. On a function it integrates the formula body with respect to the selected variable and keeps the formula's parameter, as D does. The result has no constant of integration.

`integrate(a, b, f)` evaluates the bounds as scalars and converts f to a formula with parameter p and body b. It returns the antiderivative's difference at the bounds only when two conditions hold. Otherwise the integral stays held. An infinite bound also keeps it held, since an improper integral needs a limit.

1. **The integrand is continuous for every real p.** The fundamental theorem needs this: the antiderivative -1/x of 1/x^2 gives -2 over [-1, 1], while the integral diverges at the pole. The test is structural. An integrand passes when it is built from p and constants free of p using sums, products, powers with a non-negative integer exponent, a positive number raised to a passing exponent, and sin, cos and exp of passing arguments.
2. **Every divisor the integrator introduces is a nonzero number.** The integrator divides by the coefficient it extracts from a linear argument or base, as in `exp(m*x)/m` and `(m*x + c)^(n+1)/(m*(n+1))`. `integrate(0, 1, x -> exp(rate*x))` would give `(exp(rate) - 1)/rate`, which is undefined at rate = 0, although the integral is 1. The test splits the expanded integrand into summands and each summand into its factor free of p and the rest. The rest must be built from p and rational numbers only, with no other symbol and no other constant, such as pi or sqrt(2). A coefficient the integrator extracts from the rest is then a rational number, and a zero coefficient would already have removed p from that term, since `0*x` simplifies to 0. A positive base raised to an exponent containing p must be a rational number other than 1, so its logarithm, the other divisor, is nonzero. The polynomial-power rule divides by n + 1 with n a non-negative integer. A symbolic factor free of p, such as a in `a*x`, is multiplied back after integration and is never a divisor, so `integrate(0, 1, x -> a*x)` gives a/2.

Both tests and the held fallback belong in `Integration.evalDefiniteIntegral`, which today applies the difference to any integrand it can integrate. Its one caller, `Integration.Units.definiteIntegrate`, gains the same repair, and no notebook or calculator code calls either. The calculator then calls `evalDefiniteIntegral` directly.

A function outside the integrator's lookup table, such as `abs(x)`, stays held. The `Function` arm of `integrateSimplePartial` finishes a function only when `tryUnaryPrimitive` has a primitive for it and its argument is linear in the integration variable. Any other function falls through to a held result. The integrator's `failwith` calls guard internal invariants and stay as errors.

The polynomial-power arm of `integrateSimplePartial` (Integration.fs:112-116) expands the power and integrates each summand. Expansion can leave the power unchanged: with a symbolic exponent, as in `integrate(x, (x^2 + x + 1)^n)`, or beyond Ext's expansion cap. The arm then recurses on the expression it is integrating. The arm therefore defers the power held when expansion returns it unchanged. When expansion makes progress, the arm integrates the expanded sum through the existing `Sum` arm, which already collects deferred summands, instead of forcing each summand through `justSuccess`.

`integrate(1, 2, x -> 1/x)` stays held under this rule, although the integral is ln 2. Checking singularities against numeric bounds is a separate change.

## Calculator structure

compose is the existing builtin that reads function operands through `algebraOperand` and `formulaOf`. Sum and integrate join it:

| Place | Change |
|---|---|
| Eval.fs, `Callable` | `ComposeBuiltin` becomes `FormulaBuiltin of FormulaOperation`, with `FormulaOperation = Compose \| Sum \| Integrate`. The accepted argument counts are 2 for compose, 3 for sum, and 2 or 3 for integrate. |
| Eval.fs, `applyCallable` | A call needs the smallest accepted count not below the supplied count. Fewer arguments give a partial over the rest, and more than the largest count are the arity error. Every other callable keeps one count, so its behavior is unchanged. |
| Eval.fs, `Applied` and `evalApplied` | `Compose(outer, inner)` becomes `FormulaOperationCall(operation, args)`. `evalApplied` matches the operation: compose keeps its current code, sum and definite integrate follow the sections above, and the two-argument integrate goes through `algebraIn` as D does. |
| Eval.fs, D | The variable selection inside the `Differential` arm becomes a helper shared with the indefinite integral. |
| Eval.fs, `builtinAlgebraSlots` | The slots depend on the call's completed argument count, the count the call needs by the rule above, so a partial and a complete call get the same roles. `sum` with 3 arguments has slot 2. `integrate` with 2 arguments has slot 1, and with 3 arguments slot 2. A bound is never a function slot. With `hi <- 1` and `hi(z) = total*z`, `total <- integrate(0, hi, x -> x)` gives 1/2, and the walk does not follow the function hi into a false cycle through total. |
| Eval.fs, bounded path | Sum and integrate run their expensive work on the bounded lane: the body expansion, the closed forms and the unroll for a sum, and the integrator, which expands polynomial powers, for an integral. The bounded path's timeout and busy-lane fallback today returns the first input, which suits expand and factor, whose input is a valid result. The bounded call therefore takes its fallback value explicitly. Expand and factor pass their input, and sum and integrate pass the held form, `summation p lo hi b` or the held integral, which is a correct value for any outcome. |
| Types.fs | `namedBuiltinNames` gains `sum` and `integrate`. |
| Summation.fs, Integration.fs | The guards and held fallbacks described above. |

`sum` and `integrate` become reserved builtin names. A definition such as `sum(a, b) = a + b` no longer defines a user function, and `sum <- 2` still binds a variable.

## Limits

- A pipe into a definite integral needs a lambda step, such as `square |> (g -> integrate(0, 1, g))`. `integrate(0, 1)` has two arguments and therefore reads as an indefinite integral with 0 as its variable, which is the error `integrate expects the integration variable first`.
- Held forms print through MathNet.Symbolic.Ext's formatter, with Σ and ∫, and do not read back into the calculator. Held derivatives have the same limit (docs/calculator-trace-design.md).
- Functions of several parameters need a partial or a lambda, as for D.
- The calculator does not expose products over a range, `ProductOver`. Library callers of `Expression.simplify` still meet the shared term limit for products.

## Cost

A closed form costs one expansion of the body and one pattern match per summand. Unrolling costs at most 10,000 substitutions and one simplification. Integration costs one pass of the integrator, which may expand a polynomial power first. The two definite-integral tests are one traversal of the expanded integrand. All of this runs on the bounded lane. The conversion evaluates each function body once per call, as it does for D.

## Verification at the merge point

- Property, 100 cases: for a random polynomial q of degree at most 3 with small integer coefficients, `sum(1, n, k -> q(k))` with n replaced by m in 0..30 equals the direct integer sum of q(1) to q(m), computed in the test. The property catches a wrong closed form or a wrong summand split.
- `sum(0, 3, k -> k^k)` gives 33, `sum(0, 3, k -> k*2^k)` gives 34, `sum(1, 3, k -> k*sin(k))` gives `sin(1) + 2*sin(2) + 3*sin(3)`, and `sum(0, 3, k -> ratio^k)` gives `1 + ratio + ratio^2 + ratio^3`. These catch the missing guards in `simplifySums`.
- `sum(1, 100000, k -> k)` gives 5000050000 through the closed form beyond the term limit, and `sum(1, 100000, k -> k + k^4)` gives the term-limit error. With `s <- sum(1, n, k -> k^4)` held, `n <- 100000` makes s the term-limit error instead of an unlimited unroll.
- `Expression.simplify` returns a SumOver and a ProductOver over 1..10,001 held. The two nodes are the first inclusive count past the limit, and the product catches a guard that covers only the sum.
- With a zero time limit, `sum(1, 10, k -> k^2)` returns the held sum, not its lower bound.
- `integrate(0, 1, x -> exp(rate*x))` and `integrate(0, 1, x -> exp(sin(1)*x))` stay held, and `integrate(0, 1, x -> a*x)` gives a/2. The second integrand catches a closed coefficient other than a rational number.
- `integrate(x, (x^2 + x + 1)^n)` stays held instead of recursing without end.
- With `hi <- 1` and `hi(z) = total*z`, `total <- integrate(0, hi, x -> x)` gives 1/2. With `hi <- 3`, `hi(z) = total*z` and `fromOne <- sum(1)`, `total <- (k -> k) |> fromOne(hi)` gives 6, because a saved partial keeps the value role of its remaining bound.
- `sum(0, infinity, k -> 2^k)` stays held.
- `integrate(-1, 1, x -> 1/x^2)` stays held, `integrate(0, 1, x -> x^2)` gives 1/3, and `integrate(x, abs(x))` stays held instead of failing.
- `square |> sum(1, 3)` gives 14, which catches a partial over the wrong accepted count.
- With `square(t) = t^2`, `cube <- integrate(t, square)` and `cube(3)` give 9. With `x <- 2`, `integrate(x, x^2)` gives the open-x error.
