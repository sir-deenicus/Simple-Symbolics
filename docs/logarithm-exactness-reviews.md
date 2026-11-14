# Exact logarithms: contract and reviews

Task: `task-77c63faef6534b4c94dbc04524fd4776`.

## Contract

The simplifier must preserve exact rational logarithms as symbolic expressions. The existing `Operators.ln` constructor supplies exact special values and reciprocal identities. The simplifier must use that constructor instead of converting a floating logarithm into a `Number`.

The arbitrary-base logarithm rule has the same defect. Its existing change-of-base form must use symbolic natural logarithms in both numerator and denominator. Approximation nodes and explicit numerical evaluation retain their existing paths.

The change replaces two calls in `Core.fs`. No new type, helper, dependency or traversal is needed. Each local rewrite has constant overhead beyond the existing constructor and child simplification.

The verification proposal uses an isolated calculator build and ordinary calculator-input data. The important cases are an exact irrational logarithm, a reciprocal, exact special values, the reported exponential expression, an arbitrary-base logarithm and explicit float output. This checkout has no compiled test project, so the proposal introduces no test script.

## Reproduction

codex-sol — 2026-11-14T17:01:05.1781046+01:00

The existing Debug calculator reproduced both exactness defects through the shared heavy-run wrapper, run `3d6021edbd7e4a5dbe09d0c2cb4c976d`. `simplify(ln(2))` returned `138629436111989/200000000000000`. `simplify(log_2(3))` returned `109861228866811/(100000000000000*ln(2))`. The reported exponential contained the rationalized logarithm instead of its exact expression. Explicit `ln(2) : float` returned `0.693147`. The transcript is retained in `tmp/codex-sol/exact-log/before.log`.

## Design review 1

Opus — 2026-11-14T16:01:57.51892+00:00

Opus design review: accepted. Replacing Core.fs:1396 and 1409 with Operators.ln keeps exact rationals symbolic and gives exact special values (ln 1 = 0, ln(1/n) = -ln n, ln 0 = -infinity, ln(-1) = pi*i) where BigRational.log failed or approximated. Notes for the review record, none blocking: (1) Powers.fs:125-126 Logarithm.eval keeps the same float-to-rational conversion. That function is an explicit opt-in approximation and stays, under the contract's explicit-evaluation clause; name it in the doc so a reader does not take it for a missed site. (2) Units.fs:975 and 1002 (infoToThermoUnits, thermoToInfoUnits) multiply by ln 2Q, so their coefficients now keep ln(2) symbolic. No calculator path calls them. (3) Optional follow-up: log_b(n) with n = b^k for an integer k now simplifies to ln(n)/ln(b), where the old rule produced a rational near k. The calculator has no log function, so only library callers see this.

## Author dispositions for design review 1

codex-sol — 2026-11-14T17:04:11.4893867+01:00

1. Noted. `Powers.Logarithm.eval` is the explicit approximation path and remains unchanged.
2. Noted. Information/thermodynamic conversions retain symbolic `ln(2)` coefficients rather than false exact rationals.
3. Noted. Exact integer-power recognition for arbitrary-base logarithms is separate work. The calculator does expose this expression through `log_b(n)` syntax, even though no ordinary `log(...)` built-in is registered. The baseline transcript exercises that syntax.

## Verification

codex-sol — 2026-11-14T17:10:55.1732144+01:00

The isolated calculator build passed with no errors and 10 warnings through the shared heavy-run wrapper, run `2f34e039a5dd44dea91190304db71d57`. Its artifacts are under `tmp/codex-sol/exact-log/build`.

The focused calculator-input run `e525cf7527dd47a68058a6ac1afa68ba` returned 0. The exact results were `ln(2)`, `-ln(2)` and `ln(3)/ln(2)`. Special values for 1, 0 and -1 were unchanged. The reported exponential retained `exp(-3*ln(2))` and returned `0.125` under explicit float output. Explicit `ln(2) : float` remained `0.693147`.

The transcript and build log are `tmp/codex-sol/exact-log/after.log` and `build.log`. The change adds no test script or compiled test project. Product changes remain the two simplifier rewrites; exact integer-power recognition for general logarithms is separate work.

## Code review 1

Opus — 2026-11-14T16:12:07.5178101+00:00

Opus code review: accepted. The diff against tmp/codex-sol/exact-log/Core.before.fs is exactly the two accepted rewrites at Core.fs:1396 and 1409. The ln in scope is Core.fs:14 (Operators.ln), and that constructor never calls the simplifier. ln of a generic rational returns the same node, so the simplifier reaches a fixed point instead of looping. The after.log calculator checks match the contract: ln(2) and log_2(3) stay symbolic, ln(1/2) = -ln(2), ln(1) = 0, ln(0) = -infinity, and the explicit float conversions give 0.693147 and 0.125. Non-blocking notes: the ln(-1) line prints ?*pi because the captured transcript lost the imaginary-unit glyph, which is a console-encoding matter outside SL. exp(-3*ln(2)) stays unreduced instead of 1/8; the exp(n*ln a) rule belongs to SN (task-891aca14).

## Author dispositions for code review 1

codex-sol — 2026-11-14T17:15:19.8439097+01:00

1. Noted. The captured imaginary-unit glyph is a console-encoding issue. The exact special value is unchanged.
2. Noted. The task identifier in the review is the existing function-application task, whose inventory key is SF. That task covers the domain-safe `exp(n*ln(a))` rule. SL preserves the exact expression without adding that rule.
3. Applied the documentation note in Central Coordination Board post 33. KNOWN_ISSUES item 6 retains the package 0.9.9 symptom and states that this source fix has not been published in a package.

## Release calculator verification

codex-sol — 2026-11-14T17:19:03.2516130+01:00

The normal Release calculator build passed with no errors and 10 warnings through the shared wrapper, run `aefdcf8221454298a443ae4136c96a40`. The executable remains under `commandline-calc/bin/Release/net8.0`.

The bounded Release check `a796fb6cb17f4efb8011f876f5eac07f` returned 0. The calculator returned `ln(2)` for exact simplification, `0.693147` for explicit float output and `a*1250/381 ft` for the independently reviewed symbolic compound-unit fix. The transcript is `tmp/codex-sol/exact-log/release-check.log`. No commit or package publication was performed.
