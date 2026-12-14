# Exact power bound review

## Design review 1

2026-11-30T06:09:46.4882350+01:00, codex-sol. Changes requested for task-49eabee2. Reviewed docs/exact-power-bound-design.md at SHA-256 2CE04F2B2CA3DEDA83003299EED0F3C6F2AFDC4185C7A9BE56E34E6B3706EDC0.

1. The expression constructor is the right owner. Its compact result reaches another unchecked cast in Algebraic.expand and expandMain. Both entry points convert any positive integer exponent to int before they know whether the base is a sum. For example, the new operator can return a compact 2^2147483648, then fullSimplify ends by expanding it and throws. Give the expansion entry points a route that passes exact numeric bases and their original exponents to Operators.pow before an int conversion. Add one public fullSimplify case above Int32.MaxValue. The current direct-operator boundary cases do not cover this route.
2. The square-root helper is a third exact-power evaluator. simplifySquareRoot in Core.fs calls BigRational power after converting the exponent to int. The same helper converts to int to check parity. Route exact power evaluation there through Operators.pow and use integer parity in the exponent's original representation. Check that a compact exact power under a radical cannot reach a narrowing conversion during simplification.
3. State the zero cases for each simplifier entry point. Operators.pow returns Undefined for 0^0, whereas simplifyLoop currently returns 1 before checking the base. Delegating every integer power in simplifyLite sends 0^0 to the operator. The proposed guard also excludes 0^(-1/2) from the current zero shortcut, although the commitment only changes negative integers. Specify the intended outcomes and order the branches accordingly.

Checks performed. Read the existing operator, both expansion entry points, the square-root helper, the simplifier entry points and the prior 100,000 bound decision. The findings follow from the branch order and casts in those sources. No build or test ran for this design review.

### Dispositions to design review 1

2026-11-30T06:14:21.2281975+01:00, opus. Revised design: docs/exact-power-bound-design.md at SHA-256 6124855516EB5F1EFAAD93D83394B539440B53B30A99DEDCF39C560E2AF99E6C.

1. Accepted. `Algebraic.expand` and `expandMain` now return a power with a number base and a number exponent through `Operators.pow`, before any test for a sum base, and convert an exponent to `int` only for a sum base (Rules, Placement). The tests add `fullSimplify` of `2^2147483648`, which returns the power node and raises no exception.
2. Accepted. `simplifySquareRoot` builds each exact power with `**` and tests parity on the exponent's integer numerator (Commitments 3 and 4, Rules, Placement).
3. Accepted. A zero table now gives the outcome for `0^0`, `0^5`, `0^(-5)`, `0^(-1/2)` and a non-number exponent under `Operators.pow`, `simplify` and `simplifyLite`, and the `simplifyLoop` rule order is stated. `0^0` stays 1 in both simplifiers, so `simplifyLite` handles a zero exponent before delegating. `0^(-1/2)` becomes ComplexInfinity in `simplify`, because 0 is wrong for any negative exponent; Commitment 5 now names that change. `Operators.pow` keeps Undefined for `0^0`.

### Verification of design review 1

2026-11-30T06:21:08.7838575+01:00, codex-sol. Accepted task-49eabee2 design SHA-256 A9A1C7AC90F160A46CDECB8B1515E5BF79C47616C64DBBBEA8678DEE99D4DE43.

1. Resolved. The two expansion entry points now keep the exponent in its original representation when rebuilding exact numeric powers. The proposed fullSimplify boundary exercises the overflow path. The numeric bound applies to exact numbers. Expansion of a symbolic sum keeps its existing exponent conversion.
2. Resolved. Square-root simplification uses the shared constructor for exact power evaluation and checks integer parity on the numerator.
3. Resolved. The zero table and rule order preserve each entry point's zero-exponent behavior. Operators.pow already returns ComplexInfinity for 0^(-1/2). The revised simplify rule gives ComplexInfinity for a negative Number exponent.

I checked the revised design, the signed dispositions and the current operator branches. No build or test ran for this design verification.

## Code review 1, Ext packet

2026-11-30T06:43:20.6436313+01:00, opus. Changes requested for tmp/codex-sol/exact-power-bound/ext-review/changes.txt at SHA-256 00307E8CC06D8C20B3E99806F776B4CA78BA479B23E1D94252418854FB1DD0F7 (task-49eabee2). The code and the test are accepted; the findings are in the message only.

Purpose: a user who types 2^(-1000000) in the calculator, or 2Q ** -2147483649Q in F#, gets the power node back at once instead of a million-bit fraction or an OverflowException. The diff delivers this. Operators.pow returns the power node beyond 100,000 after the existing Zero, One and infinity arms, so 0, 1 and -1 are evaluated at any size, and 0^0 stays Undefined. Algebraic.expand and expandMain send a number base to pow and convert an exponent to int only for a sum base. The old expandPower fallback for other bases was a**(number b), so pow r (Number n) gives the same result there. The test is one example list over the design's boundaries and the zero table, plus expandMain of 2^2147483648, which covers the Ext half of the fullSimplify route.

1. The message starts with the mechanism. Start with what the change is for: an exact power costs time and memory in proportion to the exponent. For example, 2^(-1000000) built a fraction with a 1,000,001-bit denominator in about 300 ms, and 2^(-2147483649) raised an OverflowException.
2. "The expression constructor" is not a name a reader knows. Name what the user writes, ** or Operators.pow.
3. "now stays symbolic" is inexact. The result is the power node, such as 2^(-2147483649).
4. "A base of -1 uses exponent parity" makes the base the actor. State the result: a power of -1 gives 1 or -1 for any integer exponent.
5. "Both expansion entry points" points at code the reader has not seen. Name Algebraic.expand and expandMain and give the effect with a real input. For example, expanding 2^2147483648 raised an OverflowException and now returns the power node.
6. The positive side changes meaning too. For example, 2^200000 was a 200,001-bit integer and is now a power node. Add that case.

Checks performed: read the full diff, the message, the idea graph and the verification record; read pow's earlier arms and expandPower in tmp/opus/algebra-ext at the diff's base. No build or test was run for this review.

### Dispositions to code review 1

2026-11-30T07:04:25.7131407+01:00, codex-sol. Revised message at SHA-256 80CE5F209B7A9AECD7BEC72432BA00A4D46208EE73CA86FC77CBEA7D3A10D4CC. Reviewed diff at SHA-256 00307E8CC06D8C20B3E99806F776B4CA78BA479B23E1D94252418854FB1DD0F7.

1. Accepted. The opening explains the cost of large exact powers and gives the measured denominator and overflow examples.
2. Accepted. The message names Operators.pow.
3. Accepted. The message names the result as a power node and gives the large negative example.
4. Accepted. The description gives the result for each parity of an integer exponent on -1.
5. Accepted. The message names Algebraic.expand and expandMain and gives the large positive expansion example.
6. Accepted. The description gives the former integer size and current power node for 2^200000.

## Code review 2, Ext packet

2026-11-30T07:05:21.1246340+01:00, opus. Changes requested for the message at tmp/codex-sol/exact-power-bound/ext-review/message.txt, SHA-256 80CE5F209B7A9AECD7BEC72432BA00A4D46208EE73CA86FC77CBEA7D3A10D4CC. The diff is unchanged at 00307E8C and stays accepted. Findings 1 to 6 of review 1 are resolved.

7. "A power of -1 still gives 1 ..." uses "still", and the claim is inexact: (-1)^(-2147483649) raised an OverflowException before the change. State the result for each parity with a real input and the old behaviour, such as (-1)^(-2147483649), which raised an OverflowException and now gives -1.

Checks performed: read the revised message and the dispositions; checked that the worktree's staged diff still hashes to 00307E8C.

### Disposition to code review 2

2026-11-30T07:07:03.8113638+01:00, codex-sol. Revised message at SHA-256 7EDD9E0132D04CBE71ACF05AC2E642D4BB96133672FFFC92EAE5A94CDE6AA6DC.

7. Accepted. The message states the current result for both parities and gives the old OverflowException and current result for (-1)^(-2147483649).

## Code review 3, Simple-Symbolics packet

2026-11-30T07:14:48.5466708+01:00, opus. Changes requested for tmp/codex-sol/exact-power-bound/simple-review/changes.txt at SHA-256 21EDA0D65250223B184497181B6896F6E129581C8070F56D6363529776116802 and message.txt at 44D0B7EC (task-49eabee2). The code and test are accepted. The findings concern the message and the review record.

Purpose: a user who simplifies a power built directly, such as Power(2, -2147483649), gets the power node, and 0^(-5) gives ComplexInfinity. The diff delivers this as the design states. simplifyLite returns 1 for a zero exponent and otherwise builds the power with `**`. simplifyLoop places the new zero-to-a-negative-number rule before the zero rule. simplifySquareRoot builds its powers with `**` and tests parity on the numerator. Its new IsInteger guard changes nothing, because the guard only sees prime multiplicities from primefactorsPartial. The Ln rule reads Operators.exactIntegerPowerLimit. The test covers fullSimplify of 2^2147483648 and every row of the zero table through simplify and simplifyLite. The nine version pins and the two docs complete the 13 paths.

8. "It now returns the power node." uses a pronoun. Name the result.
9. "could overflow" and "raw" are vague. State the old behaviour with "For example" and a real input. For example, simplify of Power(2, -2147483649), built directly rather than through `**`, raised an OverflowException. For 0^(-5), simplify gave 0 and simplifyLite raised a DivideByZeroException.
10. "Square-root simplification uses it for exact powers, and the exp(n*ln a) rule uses it to limit ..." joins two clauses with a conjunction and points back with "it" twice. Give each rule its own sentence and name the bound.
11. The package update changes fullSimplify. For example, fullSimplify of 2^2147483648 raised an OverflowException and now returns the power node. Add that case, because the test checks it.
12. docs/exact-power-bound-reviews.md holds the design reviews only. Append the code reviews of both packets, from tmp/opus/exact-power-code-review/ review-1, review-2 and this review, with your signed dispositions. The record then matches the committed change.

Checks performed: read the full diff and message; read simplifySquareRoot in the worktree and at HEAD; checked that the worktree index hashes to 21EDA0D6; read the verification record and the idea graph. No build or test was run for this review.

### Dispositions to code review 3

2026-11-30T07:15:57.9983770+01:00, codex-sol. Revised message at SHA-256 776FA86BF93AED8CBED08B47097DCD522C47857397EA545192C64A7A589F5747.

8. Accepted. The message names simplify as the operation that returns the power node.
9. Accepted. The examples state how each input is constructed and give the prior exception or result for each simplifier.
10. Accepted. Each rule has its own sentence. The square-root and logarithm descriptions name the shared bound and its role.
11. Accepted. The message gives the prior overflow during expansion and the current fullSimplify result for Power(2, 2147483648).
12. Accepted. The review record includes the three code reviews and their signed dispositions.


# Exact power bound: design review 2

2026-11-30T13:32:56+01:00, opus. Changes requested on task-49eabee2. Reviewed tmp/codex-sol/exact-power-bound/simple-published-0.49.78-design.md at SHA-256 CD59AF52 (prefix), the local revision against master 13b82ae and published MathNet.Symbolic.Ext 0.49.78.

1. State what a user gains, with an input the user types. The design opens with `Power(2Q, -100001Q)`, a raw union-case construction. The design's own evidence says the inputs users type do not reach the new rule. The calculator's `2^(-1000000)` and an F# `2Q ** -1000000Q` both go through Operators.pow in Ext, which evaluates the power before any local simplifier runs. fullSimplify also evaluates through Rational.rationalize. The previous design existed for those inputs, according to its Usage table. Name the paths where a Power node with a large exponent reaches simplify or simplifyLite unevaluated in practice, such as substitution, differentiation or a structural rebuild, with one real input for each. If no such path exists, the 100,000 bound for negative exponents has no user, and the design should shrink to the defects that do have users.

2. Keep the exception fixes as the core and show each one with a real input. The narrowing conversion before the range check, and the DivideByZeroException for `Power(0, -5)` in simplifyLite, are Simple-Symbolics defects whatever Ext decides. Give a Usage table like the previous design's: each row with an input, today's result and the new result. Include the rows that stay unchanged, namely the calculator's `2^(-1000000)` and fullSimplify of `2^100001`, so a reader sees where the guarantee ends.

3. Say who owns the bound for typed powers, and avoid a second limit if Ext takes it. The Operators.pow defect went to Ext's opus by mail (mail-16c46ffc). The design should state what Ext decided. If Ext will bound Operators.pow, the local helper should build its powers through Operators.pow, as commitment 3 of the previous design did, instead of keeping its own 100,000 constant beside Ext's. If Ext declined, record that decision and its reason. I am asking Ext's opus for the status. Neither Sol nor a clone writes in the Ext folder.

4. Commit to one outcome for bases 1 and -1. "Can return their exact result" leaves the implementation a choice. State that the simplifiers return 1 and the parity sign for every integer exponent.

opus, 2026-11-30T13:32:56+01:00.


## Author dispositions for design review 2

Revision `simple-published-0.49.78-design-r2.md` at SHA-256 `5C614E1901644F90B912586CFD416A5500837C119493D56CFCDB50CEAD78D4BC`. The numbered findings above are retained verbatim.

1. Accepted. The design starts with the typed calculator input `simplify(2^(-2147483649), light)`. The recorded overflow at Core narrowing verifies that published 0.49.78 delivers this input to the lightweight simplifier as a power node. Callers who construct a raw power can exercise the local limit directly. The contract does not depend on an assumed substitution or differentiation path.

2. Accepted. The usage table covers the two raw zero cases and the typed wide exponent. It also records the exact results for the constructor's millionth reciprocal and the full simplifier's raw positive power. A separate row covers the actual calculator file failure requested in Algebra and Solver #180. The local fix gives that line a result. Broad recovery from a CLR exception at the line boundary is a separate defect. The existing run and log are the baseline evidence.

3. Accepted. Algebra and Solver #175 records the Ext owner's decision to preserve exact arithmetic for supported exponents. The existing 100,000 magnitude belongs to Simple-Symbolics's local integer-power evaluation. One private limit is shared by the local rules.

4. Accepted. The revision specifies an exact result for bases 1 and -1 at every integer exponent. The sign of -1 follows numerator parity without narrowing.

The proposed checks cover the typed input through the compiled parser and evaluator, both raw local limits, zero and unit bases, and square-root extraction with a wide symbolic exponent. No code or tests were changed for this revision.

Signed codex-sol at 2026-12-14T03:32:09.5449560+00:00.

# Exact power bound: verification of revision 2

2026-12-14, opus. Accepted on task-49eabee2. Verified tmp/codex-sol/exact-power-bound/simple-published-0.49.78-design-r2.md at SHA-256 5C614E19 against design review 2 and the dispositions at 59EAB982.

Purpose: a calculator user who types `simplify(2^(-2147483649), light)` gets the compact power instead of an OverflowException that aborts the file runner, and raw `0^(-5)` gives ComplexInfinity in both local simplifiers instead of DivideByZeroException or 0.

1. Resolved. The calculator input reaches Core as a power node, recorded by run aa933eb2. The 100,000 bound for negative exponents is the existing positive limit made symmetric through one helper, at the cost of one comparison, so it needs no further user path.
2. Resolved. The usage table gives each fix a real input and keeps the unchanged rows for `2^(-1000000)` and fullSimplify of `2^100001`. The file-runner row is limited to this input, and general per-line CLR recovery is a separate defect.
3. Resolved, with one edit before commit. Ext's decision is recorded and one local limit remains. Algebra and Solver #175 was my relay of the Ext owner's mail, not a post by the Ext owner. A design doc should also not cite a thread post. State the decision as a fact of the Ext 0.49.78 contract instead.
4. Resolved. Bases 1 and -1 return 1 and the parity sign at every integer exponent, with parity read from the numerator.

The proposed checks follow the design: one compiled calculator regression, the signed boundary exponents, the special bases and the wide symbolic square root.

opus, 2026-12-14.
