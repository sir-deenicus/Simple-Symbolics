# Bound integer powers in the Simple-Symbolics simplifier

The revised lightweight simplifier lets the calculator return the compact power `2^(-2147483649)` for `simplify(2^(-2147483649), light)`. MathNet.Symbolic.Ext 0.49.78 preserves the power because the exponent is below `Int32.MinValue`. The current lightweight simplifier raises `OverflowException` when it tries to narrow the exponent to `int`. The local range check keeps that power intact and also bounds directly constructed powers with large negative exponents. The local zero rules give `ComplexInfinity` for raw `0^(-5)` in both simplifiers.

Design for task-49eabee2 against Simple-Symbolics master `13b82ae` and published MathNet.Symbolic.Ext 0.49.78.

## Usage

| Entry point and input | Baseline | With this design |
| --- | --- | --- |
| Calculator `simplify(2^(-2147483649), light)` | `OverflowException` while narrowing the retained exponent in Core | Returns the retained `2^(-2147483649)` power |
| `commandline-calc --file <path>` with `simplify(2^(-2147483649), light)` on line 1 | The process aborts with an unhandled `OverflowException` | The line prints the compact `2^(-2147483649)` result and the runner can proceed to the next line |
| `simplifyLite` on raw `Power(0Q, -5Q)` | `DivideByZeroException` | `ComplexInfinity` |
| `simplify` on raw `Power(0Q, -5Q)` | `0` | `ComplexInfinity` |
| Calculator `2^(-1000000)` | Exact number `1 / 2^1000000`, evaluated during construction | The same exact number, evaluated during construction |
| `fullSimplify` on raw `Power(2Q, 100001Q)` | Exact number `2^100001`, evaluated during package rationalization | The same exact number, evaluated during package rationalization |

The file sample exercises the same Core failure as the calculator expression. General per-line recovery from CLR exceptions in the file runner is a separate defect and requires its own design decision.

## Contract and ownership

MathNet.Symbolic.Ext owns the power constructor that the calculator uses for `^`. In version 0.49.78, `Operators.pow` keeps exact arithmetic for integer exponents whose magnitude fits in `Int32`. The constructor has no smaller size cutoff. In 0.49.78, an exponent with magnitude above `Int32.MaxValue` remains a power node. This explains why `2^(-1000000)` evaluates during construction and why the typed exponent below `Int32.MinValue` reaches Core as a power. The full simplifier also invokes the package's rationalization and expansion passes. Those passes can evaluate a power with an `Int32`-representable exponent after a local pass retains it. Library callers can also pass a raw `Power` directly to the local simplifiers. For example, `Power(2Q, -100001Q)` changes from an exact rational in the baseline to a compact power in either local simplifier.

Simple-Symbolics owns the magnitude limit of 100,000 for integer powers of exact numbers evaluated by `simplifyLite` and `simplify`. These simplifiers evaluate nontrivial exact bases at exponents from −100,000 through 100,000 and retain the original `Power` beyond that range. The same magnitude applies in either direction because a negative exponent can require building the same large exact integer as its positive counterpart. The existing positive limit supplies the cutoff.

For an exact numeric base, both simplifiers return `1` at exponent zero. At nonzero integer exponents, a zero base returns `0` for a positive exponent and `ComplexInfinity` for a negative exponent. At every integer exponent, base `1` returns `1` and base `-1` returns `1` for even exponents and `-1` for odd exponents. The default simplifier returns `ComplexInfinity` for zero raised to any negative numeric exponent, including a nonintegral exponent. The lightweight zero rule applies to integers.

## Placement

`Core.fs` holds one private integer-power helper and one 100,000 limit. `simplifyLite` and `simplifyLoop` use the helper for an exact numeric base and integer exponent. The helper handles bases `0`, `1` and `-1`, and obtains parity directly from the exponent numerator. For other exact bases, it compares the magnitude in the original rational representation, then narrows the exponent and reuses `BigRational.Pow` within the limit. Beyond the limit it retains the given base and exponent in `Power`. Symbolic bases use the existing power constructor. The existing `exp(n*ln a)` rewrite reads the same local limit.

The square-root helper uses the integer numerator to determine parity and leaves a nonintegral exponent inside the radical. `groupPowers id` can pass a singleton power from a product to this step with its original exponent. Any extracted integer power with a numeric base goes through the same private helper. A wide exponent can therefore reach both parity and extraction without an unchecked narrowing conversion.

The comparison inspects one exponent and adds no traversal of the expression tree. Its arithmetic cost depends on the size of the exponent representation. Exact evaluation within the limit reuses the existing implementation.

## Evidence and proposed checks

Published-package run `aa933eb2` reached the lightweight simplifier with the typed exponent retained in `Power` and failed at Core narrowing. Probe `c7ee2a43` used published 0.49.78 assemblies and raw powers with exponents `100001` and `-100001`. `Rational.reduce` retained the powers. `Rational.rationalize` and `fullSimplify` returned exact numbers for both. The baseline lightweight and default simplifiers retained the positive power and evaluated the negative one.

- A compiled parser and evaluator regression feeds `simplify(2^(-2147483649), light)` through the same parsing and evaluation functions as the calculator. It asserts that evaluation succeeds and returns a `Power` with exact base `2` and exponent `-2147483649`.
- Focused raw Core checks exercise both local simplifiers with signed boundary exponents `±100000`, the first exponents outside the limit `±100001`, and an exponent below `Int32.MinValue`. They compare the bounded results with exact values and the retained powers with their input nodes. The wide negative case detects premature narrowing in either simplifier.
- The special-base checks cover raw `0^(-5)` in both simplifiers, the default rule for a negative nonintegral exponent of zero, and the existing zero-exponent and positive zero-base outcomes. Wide even and odd exponents exercise exact results for base `-1`, and a wide exponent exercises base `1`.
- A square-root check uses the raw product `4*x^2147483652` under a square root, with a singleton power of symbolic `x`. It expects `2*x^1073741826`. The exponent is outside `Int32` and divisible by four, so the expected result uses an even exponent and the check exercises extraction without allocating a large numeric power.
