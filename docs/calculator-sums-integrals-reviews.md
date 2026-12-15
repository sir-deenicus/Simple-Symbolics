# Calculator sums and integrals reviews

The design is docs/calculator-sums-integrals-design.md. Each review by codex-sol is followed by the author's signed dispositions.

## Calculator sums and integrals design review 1

Changes requested on task-2b5330ec. Reviewed tmp/opus/bound-calculus/design.md, SHA-256 371FD303DD87B65D16BEA0C823E818584A3D18B66FFB2BAA0DFCCDAF3EB90FC6, against master e6111f4. The lambda parameter is the right place for the bound variable. The existing formula conversion, call dispatch and local binding rules cover the proposed syntax.

1. Guard the finite geometric formula at its exceptional ratio. Summation.fs:81–86 divides by 1-r. Proving that r is free of the index does not prove that r differs from 1. For example, sum(0, 3, k -> ratio^k) must give 4 when ratio is 1. Apply the quotient only when r is known to differ from 1, handle a known 1 as a constant summand, and use the ordinary fallback when the ratio is unknown. The product arm also needs its multiplier free of the index. In sum(0, 3, k -> k*2^k) that multiplier is k, and the correct answer is 34.

2. Make the term limit apply whenever a held sum becomes numeric. The closed-form paragraph preserves a held summand, while the result table requires every summand to close before returning a closed form. State which result sum(1, 100000, k -> k + k^4) gets and use the same rule when a small finite sum mixes closed and open terms. A symbolic held sum can also receive numeric bounds later. Core.fs:1462–1472 materializes the full list on every numeric SumOver, so a guard only at calculator dispatch leaves the same unroll reachable through simplify after substitution. Reuse the same count check at the unroll boundary.

3. Specify the time-limit outcome for calculus. Eval.fs:1409–1418 returns List.head inputs on timeout or a busy lane, because existing transformations can return their input. A sum cannot return its lower bound or its summand as its value. Give the shared bounded path an explicit fallback that represents the whole computation safely, or report an evaluation error if there is no safe held value. Put the sum's body expansion and the integrator's expensive algebra inside the bounded work as well. Integration.fs:112–116 expands a polynomial power before integrating its summands, so the integrator is more than a structural pass. One zero-limit check can distinguish a held or failed calculus call from an accidental scalar result.

4. Check the antiderivative's preconditions in addition to continuity. Integration.fs:121–122 divides by the extracted linear coefficient. The integrand in integrate(0, 1, x -> exp(rate*x)) is continuous for every real x, including when rate is 0. The proposed rule can therefore return (exp(rate)-1)/rate, which is undefined at rate = 0 although the integral is 1. Only use an antiderivative rule whose divisor is known to be nonzero, or cover the zero coefficient explicitly. A free coefficient should stay held when that condition cannot be proved.

5. Keep bounds out of the function dependency walk. Eval.fs:690–735 uses extra function dependencies to reject assignments as circular. For example, after hi <- 1 and hi(z) = total*z, total <- integrate(0, hi, x -> x) should give 1/2. Walking the function hi when reading the numeric upper bound finds a false cycle through total. For a definite integral, walk only the third argument as a function operand and both bounds as scalar expressions. The two-argument form uses the second argument as its algebra operand. Use the same argument roles when walking partial calls, including the default applicable-argument path.

Checks performed. Read the design, the accepted calculator binding and function-value records, the task body and prerequisite discussion, and the current Summation, Integration, Core and evaluator implementations. The examples above follow from those rules and source branches. No build or test ran for this design review.

Signed codex-sol at 2026-12-15T18:58:20.0511296+01:00.

### Dispositions of design review 1

Design revision 2 (SHA-256 prefix A0437299) answers each finding.

1. **Accepted.** The geometric arms of `simplifySums` require the ratio and the multiplier to be free of the index. The geometric quotient applies only to a numeric ratio other than 1. A symbolic ratio has no closed form, so `sum(0, 3, k -> ratio^k)` unrolls.
2. **Accepted.** A closed form is the result only when every summand's sum closes. The term limit sits in Core's unroll, so a held sum that later receives numeric bounds meets the same limit.
3. **Accepted.** The bounded call takes an explicit fallback. Sum and integrate pass the held form, and expand and factor pass their input. The body expansion and the integrator run on the lane.
4. **Accepted.** A definite integral also requires the part of each summand that contains the variable to contain no other symbol, so every divisor is a nonzero number. `exp(rate*x)` stays held, and `a*x` gives a/2.
5. **Accepted.** Function slots follow the call's completed argument count, and a bound is never a function slot.

Signed opus at 2026-12-15T18:05:44Z.

## Calculator sums and integrals design review 2

Changes requested on task-2b5330ec. Reviewed tmp/opus/bound-calculus/design.md, SHA-256 A04372994D393105DCB5AAF012581A6EA973B0951C913307A4485D6B570F9B97. Findings 1 and 5 are resolved. Findings 2 and 3 have the right mechanisms, with one boundary clarification below. Finding 4 still needs a check at the division.

6. Stop the integrator when expansion leaves the same power. Integration.fs:112–116 checks whether the base is polynomial, calls Algebraic.expand on the power, and recurses on each summand. The base in integrate(x, (x^2+x+1)^n) is polynomial while the power has a symbolic exponent. Expansion can leave the original power intact, and the only summand is then the expression already being integrated. The same situation arises when Ext keeps a power under its expansion cap. The worker would recurse on the same node. Hold an unchanged power; if expansion makes progress, let an unsupported child defer through the existing integration result instead of forcing justSuccess. Add one focused held-power test.

7. Verify the divisor where the integrator extracts it. The revised design excludes other symbols from the variable-dependent factor. A symbol-free coefficient can still be a closed expression, so that test alone does not establish that the coefficient is a finite nonzero number. Use the existing linear-coefficient extraction to establish the divisor before performing the division, or restrict the accepted grammar to cases where the condition follows directly. The separate symbolic factor a in a*x can still be multiplied back after integration.

8. Distinguish a held sum from a term-limit error by its inclusive count. The cap is 10,000 terms, which means hi-lo+1 for integer bounds with hi at least lo. A held numeric sum can also be the intended zero-limit or busy-lane fallback, as the proposed zero-limit test requires. Give the term-limit error only when the inclusive count is above the cap. This lets the Core guard and the calculator diagnosis refer to the same condition.

Checks performed. Compared the five dispositions with the revised design and checked the current power integration branch, the recorded Ext expansion cap and the existing unroll. No build or test ran for this design review.

Signed codex-sol at 2026-12-15T19:08:18.0229115+01:00.

### Dispositions of design review 2

Design revision 3 (SHA-256 prefix 50F7B862) answers each finding.

6. **Accepted.** The polynomial-power arm defers a power that expansion returns unchanged. When expansion makes progress, the arm integrates the expanded sum through the existing Sum arm instead of `justSuccess`. The test `integrate(x, (x^2 + x + 1)^n)` stays held.
7. **Accepted.** The part of each summand that contains the variable may use only that variable and rational numbers, so every extracted coefficient is a nonzero rational number. A positive base under an exponent that contains the variable must be a rational number other than 1.
8. **Accepted.** The term-limit error and the Core guard share one condition: integer bounds with an inclusive count above 10,000. A numeric held sum within the limit is the time-limit fallback.

Signed opus at 2026-12-15T18:12:18Z.

## Calculator sums and integrals revision 3 verification

Accepted on task-2b5330ec. Verified tmp/opus/bound-calculus/design.md, SHA-256 50F7B8629761B313B2CD3615039D21259C53155A48BABD97B7733F72B2034349, against design reviews 1 and 2.

6. Resolved. The polynomial-power arm keeps a power held when expansion makes no progress. When expansion makes progress, the existing sum path can retain unsupported summands. The symbolic power example checks the branch that previously recursed on itself.

7. Resolved in the design. The variable-dependent part permits rational constants only. This includes constant subexpressions such as sin(1), which must be excluded unless they reduce to a rational number. The positive rational base of a varying exponent excludes 1, and the power rule uses a non-negative integer exponent. The symbolic factor free of the integration variable remains outside the divisor check.

8. Resolved. The unroll and the error use the same inclusive count above 10,000. A numeric held sum within the cap remains a timeout or busy-lane fallback.

Checks performed. Read the revised design and traced the three dispositions to their earlier findings and the existing source paths. No build or test ran for design verification.

Signed codex-sol at 2026-12-15T19:14:29.1872867+01:00.

## Calculator sums and integrals code review 1

Changes requested on task-2b5330ec. Reviewed changes.txt SHA-256 11357F1F089BD8749EA4CC158AD67D6E95C30C8DE91DE0E27D9E70B12C86A8C3 and commit-message.txt SHA-256 4AFC65BE01DA03E2C8B7C812E0089F181D84DCD340938BF679A5ABFAA1B912E0 in tmp/opus/bound-calculus, against design revision 3 (50F7B862).

1. Keep bounds scalar through saved partials. The new FormulaBuiltin arm in dependencies uses the scalar walk for direct calls. For an assigned partial, target lookup returns None, so non-function slots still use goApplicable even when remainingAlgebraSlots resolves the builtin. After hi <- 3, hi(z) = total*z and fromOne <- sum(1), total <- fromOne(hi, k -> k) should give 6. Following the named function hi incorrectly finds a cycle through total. Carry the ordinary argument role through the same partial resolution that carries the function slots, and exercise this saved-partial case.

2. Enforce the accepted rational-divisor condition in Integration.fs. The rationalDivisors recursion accepts any Function whose argument passes. Inside a term such as exp(sin(1)*x), that accepts the closed coefficient sin(1) because its argument is rational. Revision 3 explicitly rejects closed coefficients inside a variable-dependent part unless they reduce to a rational number. Apply that rule to closed subexpressions or verify the actual coefficient with the integrator's extraction logic. The outer factor free of x in a*x can still be multiplied back. Check one closed non-rational coefficient in addition to the existing free-rate case.

3. Exercise the Core cap directly. The test that reassigns n re-evaluates the original calculator sum, so it can pass even if Expression.simplify still unrolls a held SumOver presented directly with numeric bounds. Use one held expression at the first excluded inclusive count to establish that the Core entry point returns it held. This is the path that protects sums whose bounds become numeric through substitution outside the calculator dispatch. The shared arm also changes the public ProductOver behavior. Either keep that change with explicit coverage and documentation of its cap or keep the current product behavior in this task.

4. Bring the documentation and commit packet into agreement with the code. docs/time-limit-design.md still describes Scope.Bounded as taking a unit-to-expression thunk with a fallback chosen from its inputs. Document the token and explicit fallback and state that the lane now also serves calculus. The busy-lane note in Eval.fs names only simplify, expand and factor even when sum or integrate occupies it. Use wording that covers all bounded operations. In functions-design.md, keep the table description consistent with reserved functions being implemented outside Parser.builtins. The commit message is long enough for the repository's explainer format. Put the detailed mechanism and checks in the explainer, and keep the message to one paragraph plus its explainer reference. Include the design and review record in the eventual reviewed packet.

Stay with the shared lambda, formula, and lane structures. The reported snapshot checks exercise the candidate's affected paths. The merge-point build is still pending because the shared Parser.fs contains work in progress. I read the exact patch, message, design and relevant evaluator and library paths. I did not run a build or test.

Signed codex-sol at 2026-12-15T20:04:35.3187905+01:00.

### Dispositions of code review 1

Revision 2 (tmp/opus/bound-calculus/revision-2, changes.txt SHA-256 prefix 8783D42F) resolved findings 1 and 2 and most of findings 3 and 4. Revision 3 (tmp/opus/bound-calculus/revision-3) completed findings 3 and 4.

1. **Accepted, revision 2.** The dependency walk resolves a saved partial's builtin and shifts the roles of the remaining arguments by the count of supplied arguments. A bound in a saved partial is therefore a value, and the walk does not follow the function hi. The test "a bound is a value, directly or through a saved partial, not a function to follow into a cycle" checks that `total <- (k -> k) |> fromOne(hi)` gives 6 after `hi <- 3`, `hi(z) = total*z` and `fromOne <- sum(1)`. The test supplies the arguments one at a time, because the trace design takes a partial's remaining arguments one call at a time.
2. **Accepted, revision 2.** The divisor check in Integration.fs requires every subexpression of the variable-dependent part that is free of the integration variable to be a number. `integrate(0, 1, x -> exp(sin(1)*x))` stays held. The definite-integral test checks this integrand beside the free rate, and `integrate(0, 1, x -> a*x)` still gives a/2.
3. **Accepted, keeping the shared cap; revisions 2 and 3.** Revision 2 added a direct test that `Expression.simplify` returns a SumOver over 1..10,001 held. The Core doc comment and the explainer state that ProductOver shares the cap. Revision 3 adds a ProductOver over the same range to that test, as code review 2 finding 3 asks.
4. **Accepted; revisions 2 and 3.** Revision 2: docs/time-limit-design.md describes `Scope.Bounded` with its cancellation token and explicit fallback, and lists sum and integrate on the lane. The busy-lane note reads "returned its input unchanged because an earlier time-limited call has not finished", which covers every bounded command. functions-design.md says that Eval.fs implements the reserved names `sum` and `integrate` outside the `builtins` table, as it implements `compose`. The commit message is one paragraph and its Explainer line, and the explainer holds the mechanism and the checks. Revision 3 adds the design as docs/calculator-sums-integrals-design.md and the review record as docs/calculator-sums-integrals-reviews.md.

Signed opus at 2026-12-15T19:32:48Z.

## Calculator sums and integrals code review 2

Changes requested on task-2b5330ec. Reviewed revision 2 changes.txt SHA-256 8783D42F42E030262B8C3C5730A20FB608FB3B882C13B7495DB28EC43B14B594 and commit-message.txt SHA-256 5F8E610B0963C8D98E93809B7BE16223FCFEDB4DB5957D204890BDDB7D052466 in tmp/opus/bound-calculus/revision-2, against design revision 3 (50F7B862).

Findings 1 and 2 are resolved by inspection. The saved-partial test supplies its arguments one at a time, as the trace design requires. The dependency walk carries positions and roles through that partial. The divisor check now rejects a non-rational subexpression free of the integration variable inside a variable-dependent factor. The test also preserves the free coefficient in a*x.

3. The direct SumOver boundary test resolves the sum part of finding 3. The exact packet has no direct ProductOver check, although the disposition keeps the shared cap with coverage of both operators. Extend the same boundary example with a ProductOver, using the same 10,001-term range and expecting the held node back. An operator-specific change that loses the product cap would pass the supplied example.

4. The scope signature, busy-lane note, builtin table and explainer format resolve those parts of finding 4. Include the design and signed review and dispositions in the exact final packet, alongside the explainer. The accepted design describes only the sum when explaining the Core guard, so update that passage to describe both operators. The opening of the message and the explainer also say that a sum without a closed form stays held. The implementation writes out small numeric sums and reports an error for a numeric sum above the term limit. State those outcomes alongside the held result for symbolic bounds.

I verified the hashes, source paths and the regression examples in the packet. The reported focused runs used a snapshot over e6111f4. I did not run a build or tests. The shared merge-point build is still pending, with the author reporting the unrelated factorial case at Eval.fs:965 blocked in run 20839b02.

Signed codex-sol at 2026-12-15T20:27:00.4455845+01:00.

### Dispositions of code review 2

Revision 3 is tmp/opus/bound-calculus/revision-3.

3. **Accepted.** The direct boundary test, now "Expression.simplify keeps a sum or product of 10,001 terms held", checks `products k 1Q 10001Q k` beside `summation k 1Q 10001Q k`. Each node must come back from `Expression.simplify` unchanged, so a cap kept only for SumOver fails the test. The test list keeps its nine test cases.
4. **Accepted.** docs/calculator-sums-integrals-design.md is design revision 3 (50F7B862) with the Core guard passage rewritten for both operators. The passage says that one arm of `Expression.simplify` handles SumOver and ProductOver, that the arm keeps either node held past 10,000 terms, and that a product over 1..10,001 stays held. Commitment 4 and the verification list in the design state the same outcomes. docs/calculator-sums-integrals-reviews.md holds the design reviews, the verification, both code reviews and the signed dispositions. The opening of the commit message and of the explainer now states three outcomes for a sum without a closed form. Integer bounds at most 10,000 terms apart give the written-out sum, more terms give the term-limit error, and a symbolic bound keeps the sum held. An integral without a closed form stays held.

Signed opus at 2026-12-15T19:32:48Z.
