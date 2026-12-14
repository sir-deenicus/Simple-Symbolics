# Real roots of quartics

A user who solves a quartic gets every real root as a real value that ToFloat converts, and gets correct roots for the quartics that returned wrong values or raised before this design.

## Usage

```fsharp
solveFor x (Equation(x**4 - 3*x**2 + 1, 0Q))
```

Before this design, the four roots were 0.6180339887498951 - 1.339e-17*i and similar values, so ToFloat returned None for each. After the change the roots are the exact radicals ±sqrt((3 - sqrt 5)/2) and ±sqrt((3 + sqrt 5)/2), and ToFloat gives ±0.618... and ±1.618....

Further examples, each with the result before this design:
- `x^4 - x^2 - 1 = 0` gives ±sqrt((1 + sqrt 5)/2), about ±1.272, and ±i*sqrt((sqrt 5 - 1)/2), about ±0.786i. Before this design, the real roots came out as ±0.7071 ± 9.1e-9*i, which were wrong.
- `x^4 + x^3 - 3x^2 - x + 1 = 0` gives four real floats with no imaginary part. Before this design, its roots carried imaginary parts of order 1e-17.
- `x^4 - 6x^2 + x - 3 = 0` gives two real floats and a conjugate pair. Before this design, solveFor raised "The remaining polynomial has no complete supported formula", because quarticSolve divided 0 by 0.

## Background

Before this design, quarticSolve in Simple-Symbolics/Solving.fs solved a x^4 + b x^3 + c x^2 + d x + e by the general formula, entirely in Numerics.Complex floats. Dividing by a and substituting x = y - b/(4a) gives the depressed quartic y^4 + p y^2 + q y + r with the same roots shifted by b/(4a).

- The discriminant of the depressed quartic is Δ = 256r^3 - 128p^2 r^2 + 144p q^2 r - 27q^4 + 16p^4 r - 4p^3 q^2. The quartic has two real roots when Δ < 0. When Δ > 0, it has four real roots if p < 0 and p^2 - 4r > 0, and none otherwise.
- When q ≠ 0, the quartic factors over the reals as (y^2 + s y + t)(y^2 - s y + v), where z = s^2 is a positive root of the resolvent cubic g(z) = z^3 + 2p z^2 + (p^2 - 4r) z - q^2. Each positive root of g gives such a factorisation. The two factors have the radicands w1 = -z - 2p + 2q/s and w2 = -z - 2p - 2q/s.

Before this design, the float computation failed in three ways:
- When Δ > 0, the cube root Q in the formula was complex, and Q + D0/Q is real only in exact arithmetic. In floats the sum kept an imaginary part of about 1e-15, and every root inherited the residue.
- When the radicand of Q was negative, Complex.Pow took the principal complex cube root instead of the real one. When D0 = 0 and D1 < 0, the radicand was 0, so Q = 0 and D0/Q was NaN.
- When q = 0, g has the root 0, and the formula could take that root, so s = 0 and q/s had no value. The float s was a tiny imaginary number or exactly 0, so the roots came out wrong or NaN.

Before this design, 86 of the monic quartics with integer coefficients in [-3, 3] had fewer converting roots than real roots, and 21 more raised.

## Commitments

1. quarticSolve keeps its signature, `Expression[] -> Complex[]` with the constant term first. A coefficient without a numeric value, such as a parameter k, still gives `[||]`, and solveFor still reports the formula as unavailable.
2. Every decision is the sign of a polynomial in the coefficients: q, Δ, p, p^2 - 4r and r. These are computed as Expressions. With rational coefficients each one is a Number, and its sign is exact. With a surd or float coefficient, the sign is the sign of the float value, as cubicSolveSymbolic does. No decision uses a tolerance.
3. When q = 0, the depressed quartic is a quadratic in u = y^2, and the roots are exact Expressions:
   - When p^2 - 4r ≥ 0, u = (-p ± sqrt(p^2 - 4r))/2. The larger u is nonnegative exactly when p ≤ 0 or r ≤ 0. The smaller u is nonnegative exactly when p ≤ 0 and r ≥ 0. A nonnegative u gives y = ±sqrt u, and a negative u gives y = ±i sqrt(-u).
   - When p^2 - 4r < 0, then r > 0, and the roots are y = ±α ± iβ with α = sqrt((sqrt r - p/2)/2) and β = sqrt((sqrt r + p/2)/2).
   With rational coefficients the roots are exact radicals, and with float coefficients they are floats.
4. When q ≠ 0, the roots are floats computed in real arithmetic, with no cube root and no complex intermediate:
   - The coefficients 2p, p^2 - 4r and q^2 of g are computed as Expressions. With rational coefficients they are exact Numbers.
   - z is a positive root of g, and g(0) = -q^2 < 0. The Cauchy bound B = 1 + max(|2p|, |p^2 - 4r|, q^2) is computed from the float values of the coefficients of g. B can round below the exact bound, so B*(1 + 1e-15) is only a candidate upper endpoint. The exact sign of g at the candidate confirms the endpoint. While g is not positive at the candidate, the candidate doubles. An exact zero of g at the candidate is z itself. A safeguarded Newton iteration starts at the confirmed endpoint and keeps a bracket [lo, hi] with g(lo) < 0 < g(hi). Each candidate z is a float. With rational coefficients, a float is a dyadic rational, so g(z) is computed exactly as a Number from the exact coefficients. The endpoint check and every bracket update use the exact sign of g(z). A Newton step in floats only proposes the next point. A proposal is used only when it lies strictly inside the bracket, so a NaN or infinite proposal never sets an endpoint. Bisection replaces any step that leaves the bracket or fails to halve the bracket. The iteration stops when the bracket can shrink no further in floats or the exact g(z) is 0. A float rounding of g can have a root that g lacks. For example, the rounded resolvent of (x^2 - 2)((x - 1)^2 + 2^-200) has a root at 2, where the exact g is positive, so the exact bracket closes on the true root near 1. The bracket keeps z positive. A tiny z in the normal binary64 range comes out to full relative precision. For example, y^4 + y^2 + 2^-30 y - 3/4 has z close to 2^-62, where the cube-root formula gives 0.
   - z must have a bracket in binary64. quarticSolve returns `[||]`, and solveFor reports the formula as unavailable, in three cases. A coefficient of g has no finite float value. The candidate upper endpoint, or a doubling of it, is not finite before g is positive there. The bracket closes as [0, 2^-1074], because z lies below the least positive binary64 value.
   - s = sqrt z. The real roots of the two factors are (-s ± sqrt w1)/2 and (s ± sqrt w2)/2, and a negative radicand gives a conjugate pair.
5. When q ≠ 0 and Δ ≠ 0, the real-root count fixes the sign of each radicand. Both are nonnegative for four real roots, and both negative for none. For two real roots, w1 - w2 = 4q/s, so w1 is the nonnegative one when q > 0, and w2 when q < 0. Each radicand keeps its float magnitude and takes the sign that the count requires. A nonnegative radicand gives two real roots with imaginary part exactly 0.0. A negative radicand gives a conjugate pair with a nonzero imaginary part.
6. A radicand that the count requires to be negative can compute as exactly 0 when the pair of roots lies closer together than binary64 can separate from the other terms. quarticSolve then returns `[||]`, and solveFor reports the formula as unavailable. A zero imaginary part would pass a non-real root as real. When rounding instead leaves a tiny nonzero radicand, commitment 5 applies: the pair comes back non-real, and its imaginary part comes from rounding. For example, (x^2 - 2)((x - 1)^2 + 2^-200) gives ±sqrt 2 and 1 ± 1.49e-8*i, where the true imaginary part is 2^-100. Whether such a radicand rounds to 0 depends on the float conversion of p, q and r, so no input fixes the exactly-zero outcome in a test.
7. The rational-root step and the conversion of formula roots to Expressions in solveFor stay as they are. Complex.toExpression (Complex.fs:381) turns a root with imaginary part 0.0 into a real Approximation, and ToFloat returns Some for it (heavy-run check 80b0970afc1e4db59f23a98360b108c0).

## Placement

- quarticSolve is rewritten in place in Solving.fs. The function first returns `[||]` when a coefficient has no float value. It then divides the coefficients by a, computes p, q, r and Δ, and takes the branch of commitment 3 or 4.
- A private function in Solving.fs returns the sign of a numeric Expression. A Number gives its exact sign, and any other Expression gives the sign of its float value.
- A private function in Solving.fs finds the positive root of g by the safeguarded Newton iteration of commitment 4, in about twenty-five lines. The function returns an option, and None stands for a z without a binary64 bracket.
- The quadratic formula in quadraticSolve moves into a function of the three coefficients, which quadraticSolve then calls. The q = 0 branch calls the same function for u, so both share the formula and its simplification.
- solveFor needs no change. quarticSolve has no other compiled caller, and Simple-Symbolics/cubic-quartics.fsx defines its own copy.

## Cost

quarticSolve does a fixed number of Expression operations on five coefficients. The Newton iteration evaluates the cubic a few times when Newton steps converge and at most about two thousand times when bisection takes over, because a binary64 bracket can halve about that many times. The upper endpoint costs one evaluation, and one more for each doubling. With rational coefficients each evaluation is exact arithmetic on a dyadic rational, whose denominator has at most about 1100 bits, and each Newton proposal is one float evaluation. The q = 0 branch simplifies four radicals. That cost is small next to the rational-root search that precedes the call.

## Libraries considered

- MathNet.Numerics' RobustNewtonRaphson brackets Newton steps in the same way. Its stopping test uses an absolute accuracy. For y^4 + y^2 + 2^-30 y - 3/4, |g(0)| = 2^-60 already passes any practical absolute accuracy, so the routine would return z = 0. The iteration of commitment 4 stops at the resolution of the floats instead.
- MathNet.Numerics' FindRoots.Polynomial computes the eigenvalues of the companion matrix. Whether a root comes back real depends on how the iteration converges, so a close pair of real roots can come back as a complex pair. The exact count of commitment 5 decides realness without a tolerance.
- cubicSolveSymbolic could solve the resolvent cubic exactly, and the general formula could give exact roots for every quartic. Their float values lose the same digits as the formula before this design when z is tiny, and the exact expressions are large. The exact form is therefore kept to the q = 0 case, where the radicals stay short.

## Limits

- When q ≠ 0, the roots are floats, as they were before this design.
- When a non-real pair lies closer together than binary64 resolves, its imaginary part can be far larger than the true one, such as 1.49e-8 for 2^-100. When the radicand rounds to exactly 0, quarticSolve returns no roots (commitment 6), and any real roots of the same quartic are lost with them. Keeping the real pair would need a result type that carries some roots and an unresolved remainder, for quarticSolve and its caller. Such pairs need extreme coefficients, such as 2^-200.
- With a surd or float coefficient, the signs come from floats. A quartic at or very close to a repeated root can then be classified wrongly. For example, the expansion of (x - sqrt 2)^4 gives roots wrong in the fourth digit, from ill-conditioning, both before this design and after the change.
- Δ = 0 with q ≠ 0 does not reach quarticSolve from solveFor when the coefficients are rational. Rational roots are removed first. A quartic over Q with no rational root has a repeated root only when the quartic is the square of a quadratic, and the depressed form of that square has q = 0. A direct caller that passes such a quartic gets the signs of the radicands from their float values, so a double root can keep a rounding-size imaginary part.
- z must lie between 2^-1074 and a finite binary64 upper endpoint, as commitment 4 states. Otherwise quarticSolve returns no roots, and any real roots of the same quartic are lost with them. For example, y^4 + y - (2^1022 - 2^969) has the resolvent z^3 + (2^1024 - 2^971) z - 1, and 2^1024 - 2^971 is Double.MaxValue. The float Cauchy bound of that resolvent is infinite. y^4 + 2^-500 y - 2^500 has a resolvent root below 2^-1502, so the bracket closes against 0. A coefficient of g can also lie in binary64 range and still have no float value. For example, y^4 + 2^-550 y^2 + y + 100 has the coefficient -400 + 2^-1100. Its numerator and denominator both lie beyond binary64, and ToFloat returns None for it.
- p, q and the shift enter the radicands as floats. A value among them that over- or underflows binary64 is outside this design.

## Verification at the merge point

Proposed tests, each with the defect it catches:

1. Grid. Take every monic quartic with integer coefficients in [-3, 3] whose discriminant, computed exactly in the test, is nonzero. Compare the roots from solveFor with a reference model, FindRoots.Polynomial in MathNet.Numerics. The reference counts a root as real when its imaginary part is below 1e-6. Simple roots of these small integer quartics lie far enough apart for that tolerance, which applies to the reference only. The test checks three things. The distinct values with ToFloat Some match the distinct real reference roots within 1e-6. Every root, evaluated in complex floats, has |f(root)| ≤ 1e-6. No call raises. The test catches the imaginary residue, the wrong q = 0 roots and the NaN cases.
2. Repeated roots, with roots known from the factors the test multiplies out: (x^2 + x - 1)^2, a double irrational pair with q = 0, and (x + 1)^3 (x - 1), removed by the rational-root step. The test catches a double root reported as a complex pair or with a wrong multiplicity.
3. Exact q = 0 roots. The roots of x^4 - x^2 - 1 = 0 contain no Approximation. The test catches a q = 0 branch that computes in floats.
4. Hard Ferrari inputs, compared with the reference model: y^4 + y^2 + 2^-30 y - 3/4, whose z is close to 2^-62, and x^4 - 6x^2 + x - 3, which raised before this design. The test catches z rounding to 0 and the 0/0 of the earlier cube root.
5. Float coefficient. x^4 + x^3 - 3.5x^2 - x + 1 = 0, with 3.5 written as a float, has q = 7/8 and four real roots. All four roots convert with ToFloat and match the reference model. The test catches sign decisions that work only for Number coefficients.
6. Unseparable pair. For (x^2 - 2)((x - 1)^2 + 2^-200) = 0, exactly two roots pass ToFloat, and they match ±sqrt 2 within 1e-12. The other two roots have nonzero imaginary parts and real parts within 1e-6 of 1. The case exercises the exact bracket signs of commitment 4, because the rounded resolvent has a spurious root at 2. The test catches a bracket that closes on that spurious root, and a non-real pair reported as real. The exactly-zero radicand of commitment 6 has no test, because no input fixes that outcome.
7. Resolvent root outside binary64. y^4 + y - (2^1022 - 2^969) and y^4 + 2^-500 y - 2^500 each give `[||]` from quarticSolve. The test calls quarticSolve directly, because solveFor would also reject the NaN roots that an infinite z gives. The test catches an infinite upper endpoint used as z, and a bracket stuck at [0, 2^-1074] that returns 2^-1074 as z.
