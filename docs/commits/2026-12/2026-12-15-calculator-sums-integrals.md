# Calculator sums and integrals

Commit subject: feat(mathlang): add sum and integrate to the calculator

A calculator user can now sum and integrate a unary function, and the function's parameter is the bound variable. `sum(1, 10, k -> k^2)` gives 385, and `sum(1, n, k -> k^2)` gives the closed form `1/6*n*(n + 1)*(2*n + 1)`. `integrate(0, 1, x -> x^2)` gives 1/3. A sum without a closed form that the calculator can check is written out when its integer bounds are at most 10,000 terms apart. A numeric sum over more terms gives the term-limit error, and a sum with a symbolic bound stays held. An integral without a closed form that the calculator can check stays held.

## What existed

Simple-Symbolics already had the library parts. `Summation.simplifySums` closes the sum of a polynomial or geometric summand. `Expression.simplify` writes out a sum or product over a range with numeric bounds. `Integration.evalIntegral` integrates an expression, and `Integration.evalDefiniteIntegral` takes the antiderivative's difference at the bounds. The calculator's D, simplify and compose already convert a unary calculator function into a formula, a scalar body over a fresh parameter. Expensive calculator commands already run on the session's bounded lane under the session's time limit (docs/time-limit-design.md).

Several of the library parts gave wrong answers or failed on inputs that a calculator user can type:

- The arithmetic arms of `simplifySums` did not check that the common difference is free of the index, so the sum of `k*sin(k)` took the arithmetic-series formula with sin(k) as the difference. The geometric arms did not check the ratio, so the sum of `k^k` for k from 0 to 3 gave `(1 - k^4)/(1 - k)` in place of 33.
- `Expression.simplify` wrote out every term, so simplifying a sum of `k^4` for k from 1 to 10^9 would exhaust memory before any time limit could stop the worker.
- `evalDefiniteIntegral` applied the fundamental theorem to every integrand. Over [-1, 1], the antiderivative -1/x of 1/x^2 gave -2 for a divergent integral. Over [0, 1], `exp(rate*x)` gave `(exp(rate) - 1)/rate`, which is undefined at rate = 0, although the integral is 1.
- The integrator threw `function unmet` for a function such as abs(x). The integral of `(x^2 + x + 1)^n` recursed without end.

## The calculator commands

`sum(lo, hi, f)` and `integrate(a, b, f)` take the bounds first and the function last. `integrate(x, e)` is the indefinite integral and takes the variable first, as `D(x, e)` does. The function operand can be a lambda, a named one-parameter function or a partial with one argument left. A partial therefore fixes the bounds, and a pipe supplies the function, so `square |> sum(1, 3)` gives 14 with `square(t) = t^2`. The bounds read the outer scope. The indefinite integral follows the rules of D: an assigned variable is the open-x error, an equation has each side integrated, and a function operand gives a function. `sum` and `integrate` are now reserved builtin names.

Eval.fs replaces `ComposeBuiltin` with `FormulaBuiltin` over a `FormulaOperation` of Compose, Sum or Integrate. Each operation lists its accepted argument counts: 2 for compose, 3 for sum, and 2 or 3 for integrate. A call needs the smallest accepted count not below the supplied count, and fewer arguments give a partial. The positions of a call's function operands depend on the needed count, so `integrate` reads its function at position 1 with two arguments and at position 2 with three. A pipe into a definite integral therefore needs a lambda step, because `integrate(0, 1)` has two arguments and reads as an indefinite integral. D's variable selection moves into a helper, `inVariable`, which D and the indefinite integral share.

## Argument roles in the assignment check

The assignment check, `findCycle` in Eval.fs, walks a binding's names to refuse a cycle. The walk reads each argument of a call by a role. An algebra operand can name a user function, and the walk follows the function's body. A value, such as a bound or a number argument, contributes only its names. Any other argument may be a function that the callee applies, so the walk reads its names and follows a named function's body. A table builtin reads values. D, sum and integrate read their function operands as algebra operands and every other argument as a value.

A partial saved in a variable keeps the roles of its remaining arguments. The walk resolves the saved partial's builtin and shifts the roles by the count of supplied arguments. Without the roles, a bound that names both a variable and a function led the walk through the function into a false cycle. With `hi <- 3`, `hi(z) = total*z` and `fromOne <- sum(1)`, the line `total <- (k -> k) |> fromOne(hi)` now gives 6 and reports no cycle through hi.

## The bounded lane's fallback

The scope's bounded call now takes its fallback as an explicit argument, beside the command label, the input expressions and the computation. The fallback is the value when the call times out or the lane is occupied. Expand, factor and simplify pass the expression each one transforms. Sum and integrate run the body expansion, the closed forms, the written-out terms and the integrator on the lane, and pass the held sum or integral as the fallback. The held form is a correct value for any outcome. The occupied-lane note now reads `returned its input unchanged because an earlier time-limited call has not finished`, so the note covers every bounded command.

## Sums

A sum's numeric bounds must be integers, and a lower bound above the upper bound gives 0. The closed form expands the body, splits the sum over the summands, pulls out the factors free of the index and closes each summand's sum with `Summation.simplifySums`. The closed form is the result only when every summand's sum closes. Expression.simplify then folds the closed form, so `sum(1, 4, k -> k^2)` prints one number.

`simplifySums` gains guards on its arithmetic and geometric arms. The arithmetic arms require the constant term and the common difference to be free of the index. The geometric arms require a numeric ratio other than 1 and a coefficient free of the index, because the geometric quotient divides by 1 - r and a symbolic ratio may be 1. `sum(0, 3, k -> k^k)` now gives 33, and `sum(0, 3, k -> k*2^k)` gives 34. `sum(0, 3, k -> ratio^k)` unrolls into `1 + ratio + ratio^2 + ratio^3`.

Core.fs adds `Expression.unrollTermLimit`, 10,000, and `Expression.unrollsRange`. The SumOver and ProductOver arm of `Expression.simplify` writes out the terms only when both bounds are integers and the inclusive count hi - lo + 1 is at most 10,000. Any other range stays held. ProductOver shares the arm, so a product over more than 10,000 terms also stays held. A held sum or product whose bounds later become numeric through substitution meets the same limit. In the calculator, a sum without a closed form and with integer bounds at most 10,000 terms apart gives the written-out sum. More terms give the error `sum of N terms exceeds the 10000-term limit and has no closed form`, and symbolic bounds keep the sum held.

A held sum or integral names its bound variable with the lambda's written parameter, such as k. When the written name also occurs in the body or a bound, the held form keeps the internal parameter name, so the two symbols stay distinct.

## Integrals

Integration.fs changes in three places. `integrateSimplePartial` passes a function into `intFuncStraight` only for cos, sin, tan, ln, log and exp. Any other function, such as abs(x), stays held. The polynomial-power arm defers the power held when expansion returns the power unchanged, as with a symbolic exponent or a power past the expansion size cap.

`evalDefiniteIntegral` applies the fundamental theorem only for finite bounds, an integrand continuous for every real x, and divisors that are nonzero numbers. The continuity check is structural. An integrand passes when the integrand is built from x and constants free of x with sums, products, powers with a non-negative integer exponent, a positive number raised to a passing exponent, and sin, cos and exp of passing arguments.

The divisor check splits the expanded integrand into summands and each summand into its factor free of x and the rest. The rest must be built from x and rational numbers, and every subexpression of the rest that is free of x must be a number. A coefficient that the integrator extracts and divides by is then a nonzero rational number. A number raised to a power of x must not be 1, so its logarithm, the other divisor, is nonzero. `integrate(0, 1, x -> exp(rate*x))` therefore stays held, and so does `integrate(0, 1, x -> exp(sin(1)*x))`, because the check accepts no closed coefficient other than a rational number. The factor free of x, such as a in `a*x`, is multiplied back after integration and is never a divisor, so `integrate(0, 1, x -> a*x)` gives a/2. The checks are structural, so `integrate(1, 2, x -> 1/x)` stays held although the integral is ln 2.

## Limits

The calculator has no infinity literal, and `infinity` parses as an ordinary symbol. A sum whose upper bound is `infinity` therefore takes a closed form in the symbol infinity and is not held. In the unit evaluator, sum and integrate accept only dimensionless bounds and expressions. Any unit-bearing argument fails with `sum: unit-bearing arguments are not supported`, or the `integrate:` form of the same message. Held sums and integrals print with Σ and ∫ and do not read back into the calculator.

docs/calculator-sums-integrals-design.md holds the design, and docs/calculator-sums-integrals-reviews.md holds its reviews with the author's dispositions. mathlang-parsers/functions-design.md documents sum and integrate. docs/time-limit-design.md documents the explicit fallback and the calculus commands on the lane.

## Verification

tests/Simple-Symbolics.Tests/SumIntegralTests.fs adds one FsCheck property and eight examples. The property runs 100 cases. Each case draws a cubic with integer coefficients in -5..5 and an upper bound m in 0..30, and compares the closed form of `sum(1, n, k -> q(k))` at n = m with a direct bigint sum of q(1) to q(m). The examples cover the simplifySums guards, the term limit in the calculator, a SumOver and a ProductOver of 10,001 terms that `Expression.simplify` returns held, the held sum after a timeout, the definite-integral checks with a free rate and a closed coefficient, the held integrands, bounds named after a function directly and through a saved partial, and partials and function operands.

The Release test project built with the change applied to e6111f4. The focused test lists passed: Calculator sums and integrals with 9 tests, Calculator time limit with 3, Function values with 9 and Calculator trace with 25.
