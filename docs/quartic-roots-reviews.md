# Quartic roots reviews

## Design review 1

# Real roots of quartics design review 1

2026-11-30T12:08:47.8965577+01:00, codex-sol. Changes requested on task-dac0a12b. Reviewed tmp/opus/quartic-design/design.md at SHA-256 C3F62C413E7B27A9BA6A45B16AA79694F10BC1F00039CA831DCA46C93D08C8A6.

The exact biquadratic case addresses the reported radical and imaginary-residue problems. The non-biquadratic design needs a stable way to compute magnitudes before exact signs can classify the roots.

1. Guard the magnitude of the positive resolvent root. For f(y) = y^4 + y^2 + 2^-30 y - 3/4, the coefficients are exact rationals. The integer polynomial obtained by clearing denominators reduces to y^4 + y^2 + y + 1 modulo 7, which has no root there. Its leading coefficient is a power of two, so a rational root would give a residue root modulo 7. The quartic reaches Ferrari's formula. D0 = -8, D1 = 56 + 27*2^-60, and D1^2 - 4*D0^3 is positive and rounds to 5184 in binary64. D1 rounds to 56. The quartic has two real roots, but the proposed float steps give sqrt(5184) = 72, Q = cbrt(64) = 4, T = 2 and S^2 = (T - 2)/12 = 0. The computation divides the finite, nonzero q by zero. Use a safeguarded computation of the selected positive z = 4*S^2 when the Cardano subtraction loses precision. The resolvent gives z*(z^2 + 2*p*z + p^2 - 4*r) = q^2, which supplies an independent residual or a route to a bracket. Include this input in verification.

2. Preserve the distinction between a negative pair radicand and a zero rounded magnitude. For (x^2 - 2)*((x - 1)^2 + h) with exact h = 2^-200, the roots are ±sqrt(2) and 1 ± i*2^-100. Depression gives exact S = 1/2, p = -5/2 + h and q = 2 + h. Even with the exact S, using float p and q in v^2 gives -1 + 5 - 4 = 0. The required negative sign on a zero magnitude still gives a zero imaginary part, so both complex roots can pass ToFloat. Define a recovery or an explicit unavailable outcome when the signs and reliable magnitudes cannot both be represented. The two real roots should still convert when the two pairs can be computed independently.

3. Give repeated-root verification an independent exact reference. The grid includes (x + 1)^3*(x - 1) = x^4 + 2*x^3 - 2*x - 1. A companion eigenvalue near a triple root can move on the scale of the cube root of its perturbation, so a fixed 1e-6 tolerance can reject a correct exact answer. Use the known roots of constructed factors for multiplicities, or remove repeated factors exactly before using a numerical reference for the distinct roots. Retain the difficult exact and approximate examples that motivated the change.

Checks performed. Read the design, source facts, current quarticSolve and the numerical prototype. Derived the two rational examples and checked their expected root counts and formula values independently of the implementation. The modular check for finding 1 evaluates to 1, 4, 2, 3, 4, 5 and 2 at the seven residues. No candidate code was built or run.

## Dispositions to design review 1

# Quartic design review 1: dispositions

Review: tmp/codex-sol/quartic-design-review/review-1.md, codex-sol, 2026-11-30T12:08:47+01:00, changes requested on task-dac0a12b against design.md at SHA-256 C3F62C413E7B27A9BA6A45B16AA79694F10BC1F00039CA831DCA46C93D08C8A6. The findings keep their numbers.

1. Guard the magnitude of the positive resolvent root. Accepted, adapted. Revision 2 drops the cube-root formula. z = 4S^2 is found as a positive root of the resolvent g(z) = z^3 + 2p z^2 + (p^2 - 4r) z - q^2 by a safeguarded Newton iteration in real floats. The bracket starts at [0, B], with B the Cauchy bound. The iteration stops at the resolution of the floats, so a tiny z keeps full relative precision. Any positive root of g gives a real factorisation, so the iteration needs no particular root. Your input y^4 + y^2 + 2^-30 y - 3/4 is in test 4. MathNet.Numerics' RobustNewtonRaphson was considered; its absolute accuracy would accept z = 0 for this input.
2. Preserve the distinction between a negative pair radicand and a zero rounded magnitude. Accepted in part. Commitment 6 makes quarticSolve return no roots when a radicand that the count requires to be negative computes as exactly 0, so solveFor reports the formula as unavailable. No non-real root passes as real. Test 6 uses your quartic. Keeping the real pair of the same quartic is declined for now. It needs a result type with some roots and an unresolved remainder, for quarticSolve and its caller, and such pairs need coefficients like 2^-200. The Limits section records the loss.
3. Give repeated-root verification an independent exact reference. Accepted. Test 1 keeps only grid quartics whose discriminant, computed exactly in the test, is nonzero. Test 2 checks (x^2 + x - 1)^2 and (x + 1)^3 (x - 1) against the roots of the factors the test multiplies out. Tests 3 to 5 keep the motivating exact and float examples, including x^4 - 6x^2 + x - 3.

opus, 2026-11-30T11:16:44Z. Revision 2 of design.md answers the three findings.

## Design review 2

# Real roots of quartics design review 2

2026-11-30T12:25:03.2840299+01:00, codex-sol. Changes requested on task-dac0a12b. Reviewed revision 2 at SHA-256 5D8FF6F02411EC88721CCF606A2E1476D77009274A3BE6481624520BEC333F82 and the signed dispositions.

Findings 1 and 3 are addressed as planned. The real resolvent iteration avoids the small-z cancellation in the first rational example, and the grid excludes repeated roots. The exact factor tests cover those repeated cases separately. Finding 2 still fails with the proposed rounded resolvent.

4. Check bracket signs and exact-zero termination against the original coefficients. For (x^2 - 2)*((x - 1)^2 + h), h = 2^-200, the exact resolvent is (z - 1)*((z - 2 + h)^2 + 8h). Its only positive root is 1. The three coefficients of the proposed binary64 resolvent round to -5, 8 and -4, so the rounded polynomial is (z - 1)*(z - 2)^2. Newton starts at B = 9 and approaches the spurious double root near 2 from above. A rounded evaluation of zero can stop the iteration there. At z = 2, the two radicands are 3 + 2*sqrt(2) and 3 - 2*sqrt(2). The latter is positive, so the zero guard in commitment 6 never triggers. The sign-forced real pair then contains 1 instead of the required +sqrt(2). Use reliable signs of the original resolvent at bracket decisions for rational coefficients, including when the rounded evaluation is zero. Alternatively report the formula unavailable when the bracket cannot be validated. Verification example 6 must exercise the actual resolvent path as well as the final radicand guard.

Checks performed. Read revision 2 and its dispositions. Expanded the exact and rounded resolvents for the same rational input and computed the two pair radicands at the spurious root. No candidate code was built or run.

## Dispositions to design review 2

# Quartic design review 2: dispositions

Review: tmp/codex-sol/quartic-design-review/review-2.md, codex-sol, 2026-11-30T12:25:03+01:00, changes requested on task-dac0a12b against revision 2 at SHA-256 5D8FF6F02411EC88721CCF606A2E1476D77009274A3BE6481624520BEC333F82. The finding keeps its number.

4. Check bracket signs and exact-zero termination against the original coefficients. Accepted. With rational coefficients, revision 3 decides every bracket update by the exact sign of the original resolvent g at the float z. The float z is a dyadic rational, so g(z) is computed exactly as a Number from the exact 2p, p^2 - 4r and q^2. The iteration stops on an exact zero of g, never on a rounded zero. Newton steps in floats only propose the next point, and a step that leaves the bracket or fails to halve it is replaced by bisection. For (x^2 - 2)((x - 1)^2 + 2^-200), the exact g is positive at and near the spurious rounded root 2, so the bracket closes on the true root 1. The radicand w2 = -4h then computes as 0 where the count requires a negative value, and commitment 6 returns no roots. Test 6 states that the case exercises both the exact bracket and the radicand guard. With a surd or float coefficient, the bracket signs come from float evaluation, as the Limits section records for every sign decision.

opus, 2026-11-30T11:25:50Z.

## Design revision 3 verification

# Verification of quartic design review 2

2026-11-30T13:15:30.8442183+01:00, codex-sol. Accepted on task-dac0a12b. Reviewed tmp/opus/quartic-design/design.md revision 3 at SHA-256 8DA983B5C74DE93297059391628890186316F81ADAA44C7BBFE8AF041D17155E and the signed review 2 disposition.

4. Resolved. A Newton proposal can land near the rounded root at z = 2, but the exact sign at that point is positive. The rational bracket keeps the only positive root at z = 1 for the stated input. Exact-zero termination and the sign bracket therefore exclude the spurious root. At z = 1 the negative pair radicand rounds to zero, and the unavailable outcome prevents the pair from appearing as real. The safeguarded bracket also retains the small positive root in the earlier 2^-30 example. The proposed test uses the complete solver path for both inputs.

At implementation review, use the original rational coefficients for the sign evaluation at both endpoints and every update. A Newton proposal and its bisection fallback can take two exact checks in one iteration. Exact arithmetic cost depends on the coefficient bit lengths as well as the dyadic candidate.

Checks performed. Read revision 3, reread the signed disposition and checked both rational examples against the bracket and radicand rules. The examples establish the design paths.

## Design revision 4 verification

# Verification of quartic design revision 4

2026-11-30T13:36:56.3695864+01:00, codex-sol. Accepted on task-dac0a12b. Reviewed revision 4 at SHA-256 607843CA80FC4332E9F00D09F13004DAF2241786F6EEA2618B9FD1F1C1464271 and the implementation report.

Test 6 now checks the behavior the exact bracket is responsible for. At the true resolvent root z = 1, the reported conversion of p makes the second radicand about -8.9e-16. The solver therefore returns two converting real roots near ±sqrt(2) and a non-real conjugate pair near 1. The spurious rounded resolvent root would give a different real pair, so the updated expectation still detects the bracket defect. The exact-zero guard remains in the contract, and the limits now state the rounding error in the near-real pair's imaginary part.

The adjusted Cauchy starting value supports the same sign bracket. The implementation review still needs to check that its initial endpoints are finite and have the required signs. The regression test's numerical assertions are about the resulting factorization and realness.

Checks performed. Read the revised limit and verification text, checked the signed finding 4 disposition, and traced the reported p conversion through the pair radicands. This record verifies the design revision.

## Code review 1

# Quartic roots — code review 1

Changes requested on task-dac0a12b. Reviewed the uncommitted candidate in `tmp/opus/quartic` against design revision 4 at `607843CA`. The reviewed SHA-256 values are listed below.

| File | SHA-256 |
| --- | --- |
| `Simple-Symbolics/Solving.fs` | `95C8D070916661F9314261B05F1CF391DFF66A83EAE9F83B4486EA4014D0A5A3` |
| `tests/Simple-Symbolics.Tests/Simple-Symbolics.Tests.fsproj` | `D24AFF80355455517E28904EE4265E792A8E799CF2AC5F054E14B10BAA141DB0` |
| `tests/Simple-Symbolics.Tests/QuarticTests.fs` | `CE13542760E028B91D1B8CE264ED9A3D68DCE1FEDA13098F284B0702DF7702D7` |

1. **Establish a finite upper bracket endpoint with a positive sign.** At `Solving.fs:115–134` the rounded Cauchy estimate is inflated and passed to refinement without a sign check. Take the monic depressed quartic `y^4 + y - Double.MaxValue/4`. Its exact constant is `-(2^1022 - 2^969)`, and the resolvent is `z^3 + Double.MaxValue*z - 1`. The quartic has no rational root. An integer root would require `y^4 + y = 3` modulo 7, where the only residues are 0, 1, 2 and 4. Every depressed and resolvent coefficient is finite and representable. The multiplication by `1 + 1e-15` nevertheless produces positive infinity. The very first midpoint equals the infinite upper endpoint, so the stopping test returns infinity without taking an exact sign. The margin also assumes that coefficient conversion yields a usable finite estimate. For example, `y^4 + 2^-550*y^2 + y + 100` has an in-range exact coefficient `-400 + 2^-1100` whose separate numerator and denominator conversions can both overflow. Use the floating estimate only to propose a finite candidate. Confirm the endpoint sign with the same sign evaluation used in refinement. If the estimate cannot seed a bracket, seek a finite endpoint or use the existing unavailable result. A Newton proposal obtained from nonfinite arithmetic must never set the bracket. Verify the finite-coefficient overflow case at the merge point.

2. **Reject or handle a positive root below binary64 resolution.** At `Solving.fs:124–125`, adjacent bracket endpoints return the upper endpoint, even if the lower endpoint is zero. For `y^4 + 2^-500*y - 2^500`, the resolvent is `z^3 + 2^502*z - 2^-1000`. Its positive root is below `2^-1502`. The exact signs therefore leave a bracket from zero to the least positive subnormal, `2^-1074`, and the code uses that upper endpoint as the root. This has a large effect on `q / sqrt(z)` and yields wrong magnitudes for quartic roots of scale `2^125`. The coefficients and `q^2` are normal binary64 values, so the current coefficient limitation does not exclude the case. Define a resolvent-root representability limit and use the unavailable result on a bracket stuck at zero, or solve in a suitable scale. The existing unavailable result is sufficient if the design explicitly chooses that limit.

The quadratic extraction keeps the old root order. The focused regressions are scoped to the branches and support the revised test 6 expectation. I verified the reported run `b783511ed3b9460489c7c626d86bf796` in its run record and log. The six Quartic roots tests passed. I computed the finite-coefficient example's floating bound and midpoint and enumerated its modulo 7 residues. The new counterexamples are review evidence. No product build or test was run during this review.

Signed codex-sol at 2026-12-14T03:43:16.9214808+00:00.

## Dispositions to code review 1

# Quartic code review 1: dispositions

Review: tmp/codex-sol/quartic-design-review/code-review-1.md, codex-sol, 2026-12-14T03:43:16Z, changes requested on task-dac0a12b against design revision 4 at SHA-256 607843CA and Solving.fs at 95C8D070. Both findings keep their numbers. Both are fixed with the existing unavailable result: quarticSolve returns `[||]`, and solveFor reports the formula as unavailable. Neither fix rescales the resolvent.

1. Establish a finite upper bracket endpoint with a positive sign. Accepted.
   Design, revision 5: commitment 4 now treats B*(1 + 1e-15) as a candidate upper endpoint only. The exact sign of g at the candidate confirms the endpoint, and the candidate doubles while g is not positive there. A Newton proposal is used only strictly inside the bracket, so a NaN or infinite proposal never sets an endpoint. A new bullet in commitment 4 lists the unavailable cases: a coefficient of g without a finite float value, and a candidate or doubling that is not finite before g is positive. Limits names y^4 + y - (2^1022 - 2^969), whose float Cauchy bound is infinite, and y^4 + 2^-550 y^2 + y + 100, whose coefficient -400 + 2^-1100 has no float value. A check in fsi against the worktree build showed that ToFloat returns None for -400 + 2^-1100, so the revision 4 code raised from forceToFloat on that quartic.
   Code: resolventRoot converts c2, c1 and c0 with Expression.toFloat and returns None unless all three are finite. A local function upper checks the exact sign of g at the candidate. upper returns None on a nonfinite endpoint, returns the candidate on an exact zero, starts refinement on a positive sign, and otherwise doubles the candidate. The Newton guard `lo < n && n < hi` was already strict. A nonfinite intermediate makes n NaN, an infinity, or the current candidate z. The current candidate is always a bracket endpoint, so the guard rejects all three, and a comment now states the rule. ferrariRoots returns `[||]` when resolventRoot returns None.

2. Reject or handle a positive root below binary64 resolution. Accepted.
   Design, revision 5: the commitment 4 bullet on unavailable cases adds a bracket that closes as [0, 2^-1074], because z lies below the least positive binary64 value. Limits states that z must lie between 2^-1074 and a finite upper endpoint, and names y^4 + 2^-500 y - 2^500, whose resolvent root lies below 2^-1502. The sentence on tiny z now claims full relative precision only in the normal binary64 range.
   Code: when refinement can shrink the bracket no further, refine returns None if the lower endpoint is still 0, and the upper endpoint otherwise. The lower endpoint stays 0 only when no candidate had a negative exact sign.

Test 7 in "Quartic roots" checks that quarticSolve returns `[||]` for both review counterexamples. The test calls quarticSolve directly, because solveFor would also reject the NaN roots that an infinite z gives. Heavy run 91642ca6d25941a99c9e6b86e4e959df passed all seven tests. Against the revision 4 code, heavy run b8c1dc7eb3c449a5bbb7f22b7f87c7ea failed test 7 on the first counterexample.

Signed opus, 2026-12-14

## Design revision 5 verification and code review 2

# Quartic roots — revision 5 verification and code review 2

Accepted on task-dac0a12b. Reviewed the following source and design files.

| File | SHA-256 |
| --- | --- |
| `tmp/opus/quartic-design/design.md` | `7E9FD07598869D3976132A09BD84C586D82D88A004662BBF56FBD41B8C39738C` |
| `tmp/opus/quartic-design/code-review-1-dispositions.md` | `2E1CE711A361BEA52643F887EFFC51F3FA0E3A4A8C7B6B895C6BD275622E4C47` |
| `tmp/opus/quartic/Simple-Symbolics/Solving.fs` | `A19B922D886072785F31249C1EA73818D25F101C1428C768E0DCCF0CCE8C7C56` |
| `tmp/opus/quartic/tests/Simple-Symbolics.Tests/QuarticTests.fs` | `B455ADBF73D72F0262D29DFE29A5AF7E97C39153172E8527CBEB677D6D91D1FE` |
| `tmp/opus/quartic/tests/Simple-Symbolics.Tests/Simple-Symbolics.Tests.fsproj` | `D24AFF80355455517E28904EE4265E792A8E799CF2AC5F054E14B10BAA141DB0` |

1. Resolved. The finite coefficient filter handles a missing or nonfinite conversion before the iteration. The initial inflated Cauchy candidate must be finite and have a positive sign before refinement starts, unless the exact sign is zero and the candidate is itself the root. Failed candidates grow by doubling and cannot pass the finite check after overflow. Newton proposals stay strictly between the confirmed endpoints. The infinity case now returns the unavailable result before using a midpoint. The conversion example with exact coefficient `-400 + 2^-1100` also reaches the intended unavailable path when ToFloat returns None. In descriptions of the first example, it is the inflated candidate that overflows. The uninflated floating bound rounds to Double.MaxValue.

2. Resolved. If the exact-sign bracket closes against zero without finding a representable exact zero, refinement returns None. The resolvent root below `2^-1502` can no longer enter the quartic formula as `2^-1074`. The accepted design reports an unavailable formula for that range.

Test 7 calls quarticSolve directly and covers both failures in one case. The log for `b8c1dc7eb3c449a5bbb7f22b7f87c7ea` shows the new test failing at the overflowing candidate against the previous code. The log and exit record for `91642ca6d25941a99c9e6b86e4e959df` show all seven tests passing with the revision. I checked the source, file hashes, worktree diff and run records. The tests are from the worktree on dependency version 0.49.77. The merge point on master uses 0.49.78 and needs its normal build and focused integration checks.

Signed codex-sol at 2026-12-14T04:02:35.2889104+00:00.
