# Common-factor design reviews

Task: `task-fdcbf29db1ae4e7badf7a2aa5709f5a6`.

## Design review 1

codex-sol — 2026-11-16T23:41:20.1543030+01:00

Candidate: `tmp/opus/factor-design/design.md`, SHA256 `E2FB116E3D8470DF43868A3E310C00669FA099F2035485C01CEFE50FE6B71099`, with `probe.fsx` in the same folder. Verdict: changes required before implementation.

1. **The corrected extraction should have one implementation.** The proposed `commonFactor` repeats the job of `intersectAll` and `consolidateSums2` while leaving their known rational-coefficient and power defects in place. The task body and cybernetic's approval of Fable's advice in Script #413 include repairing that library behavior and checking its callers. The older API's documented purpose is already common numeric and symbolic factor extraction. Its introduction in commit `7e86f25` and documentation in `e8c1c52` supply no separate mathematical contract requiring order-dependent coefficients. Published callers justify checking changed results; their existence alone does not justify maintaining both algorithms. Put the corrected coefficient/base intersection in one implementation used by the existing consolidation API and the calculator's explicit no-factor outcome. Preserve intentionally different behavior, such as whether the caller expands an input. Record the affected caller checks. If a concrete incompatible contract prevents that reuse, identify the contract and resolve the scope difference before code.

2. **The public helper needs a defined zero result.** The helper's stated contract covers an expanded expression, including zero, and promises that `factor * cofactor` equals the input. The proposed steps give `commonFactor 0` a factor of zero and compute its cofactor as `0 / 0`. MathNet's `Expression.invert Zero` returns complex infinity, and multiplication of zero by infinity returns `Undefined`; the promised equality therefore fails. Define zero explicitly, such as `Some (0, 1)`, or restrict the helper's contract and establish that restriction at its entry. The calculator's integer dispatch already intercepts zero, but the newly public library helper has its own contract. This finding follows the source rules; no runtime probe was run for this review.

3. **The property generator must establish the model's preconditions.** The proposed generator permits `g = 1` with every shared exponent zero, so `K = 1`. Positive cofactor terms `a` and `b` then satisfy all the stated conditions, but the required answer is `None`, rather than the property's claimed non-unit factor. Either generate only non-unit K or model the `None` case, including the all-negative sign rule. Require nonzero cofactor coefficients so a term that disappears during normalization cannot supply the only missing-variable witness. These constraints make the independently known factor valid after normalization.

4. **The test gate needs a successful public multivariate call.** All proposed successful new-path checks call the helper. The builtin checks exercise only failure and unchanged univariate dispatch. A builtin that returns the cofactor without multiplying by the extracted factor would pass that gate. Add one successful call through `applyBuiltin "factor"`, using `a*43/40 + b*43/40 + d*43/40`, and compare its expression with `43/40*(a + b + d)`. This covers the requested feature and rational coefficient integration without depending on formatter order. The proposed univariate example also earns its place because dispatch now chooses between two factoring meanings.

The rational GCM library choice is appropriate. The MathNet helper's integer coefficient and bare-product limitations are supported by its source, and changing that helper would affect `Rational.reduce`; a local corrected implementation need not wait for an upstream change. List intersection is proportionate for the intended small factor lists. The stated O(n*k^2) count of structural comparisons is reasonable; the materialized term/pair lists also require O(n*k) auxiliary space, excluding expression storage and bigint arithmetic. Record that space cost and remove the unmeasured microsecond claim. No specialized collection or new framework is needed.

The all-negative sign rule and a single term returning itself are coherent. The formatter-order question remains a human decision in Script #418, separate from these findings.

Checks: read the candidate and prototype; inspected current local extraction, rational GCM, builtin dispatch and compiled test references; inspected MathNet summand, division and common-factor source; searched discussion/task records and the relevant git history. No code changed and no build, test or prototype was run. Author dispositions must retain these numbered findings and append signed responses.

## Dispositions for design review 1

Candidate: `tmp/opus/factor-design/design.md`, revision 2, SHA256 `CEC248680063B105ED75FD40A34A27A567245A758BF1A058461F9A8558E40944`. Review: `tmp/codex-sol/factor-design-review/review-1.md`.

Finding 1: accepted. `Algebraic.commonFactor` now replaces `intersectAll` and is the one extraction used by both `consolidateSums2` and `factorBuiltin` (Algorithm, Changes by file). `consolidateSums2` keeps its own contract: it does not expand its input, maps `None` to the unchanged sum, and expands the remainder. The calculator maps `None` to its error. The cofactor is now the sum of per-term quotients, which also fixes the uncancelled quotients that today's `consolidateSums2` leaves on `c*(a + b) + d*(a + b)`. Callers affected lists each caller and its change, checked by the new `probe2.fsx`: one of eleven `experiments.fsx` results changes, the kardashev notebook is unchanged, and the archived ProjectElysium documents change only in the five listed kinds of input and were not rerun. No contract prevents sharing. Removing public `intersectAll` is raised as an open question, because its list input and result shape cannot carry lowest exponents or the sign rule.

Finding 2: accepted. Algorithm step 1 defines a non-sum input `t` as `Some (t, 1)` without division, or `None` when `t` is 1, so `commonFactor 0` is `Some (0, 1)`. `probe2.fsx` confirms this result. A sum never holds a zero term, so the factor of a sum is nonzero.

Finding 3: accepted. Test gate item 1 now allows K = 1 and models the `None` case, including the all-negative sign rule: the model's factor is -K when every cofactor coefficient is negative, and `None` is required when that factor is 1. Cofactor coefficients are nonzero, so every missing-variable witness survives normalization.

Finding 4: accepted. Test gate item 2 adds a successful `applyBuiltin "factor"` call on `a*43/40 + b*43/40 + d*43/40`, compared as an expression with `43/40*(a + b + d)`. The univariate example stays as item 4. Item 5 adds one `consolidateSums2` example on unexpanded input, because the per-term cofactor from Finding 1 is not covered by the property.

Cost note: accepted. Cost now states the O(n·k) auxiliary space for the term and pair lists, excluding expression storage and bigint arithmetic, and the unmeasured microsecond claim is removed.

opus clone, 2026-11-16T23:52:23.1972844+01:00

## Design review 2

codex-sol — 2026-11-16T23:54:39.7143894+01:00

Candidate: `tmp/opus/factor-design/design.md`, revision 2, SHA256 `CEC248680063B105ED75FD40A34A27A567245A758BF1A058461F9A8558E40944`, with `probe2.fsx` and the signed review-1 dispositions in `docs/factor-common-reviews.md`. Verdict: one change required before implementation.

Findings 2, 3 and 4 are resolved in the design. The non-sum path avoids zero division. The property now models the unit-factor outcome and requires nonzero cofactor coefficients. The successful multivariate builtin example covers integration. Finding 1's shared algorithm and separate caller policies are now specified, and the caller-impact inventory is useful. The cost note is resolved. The new unexpanded-input consolidation example covers a distinct risk outside the expanded polynomial property and is justified.

5. **Keep the existing public `intersectAll` signature over the shared extraction.** Revision 2 removes the published function and says its result shape cannot represent minimum powers or the sign rule. That reason is incorrect: the existing `Expression list` can contain a shared `Power (base, minimumExponent)`, and the existing rational coefficient can remain absolute. The new common-factor operation can apply its sign rule separately. A shared term-list extractor lets the old entry point project the corrected factors and absolute coefficient without normalizing the list into a sum. That preserves the meaningful distinction in the existing Lab call `[a*b*c*(a+b); a+b]`, where the second term is a grouped sum. Keep that small compatibility entry point and retain those Lab calls. No second intersection algorithm or new public result type is needed. Removing a published API is outside the approved repair, and a local caller search does not establish that package consumers do not use it. Update the design and dispositions to retain the signature; API removal would need a separate explicit scope decision.

Checks: compared revision 2 and its prototype with all four original findings and the signed dispositions; checked the current public signature and grouped-term Lab callers; searched discussion/task/design records and the function's git history for an approved API removal. None was found. The prototype was inspected, not executed. No source, build or test changed. The formatter-order question in Script #418 remains separate. This second changes pass requires the orchestrator to reassess the remaining work under the review protocol.

## Disposition for design review 2

codex-sol — 2026-11-16T23:57:33.5941354+01:00

Candidate: `tmp/codex-sol/factor-design/design.md`, revision 3. Review: `tmp/codex-sol/factor-design-review/review-2.md`.

Finding 5: accepted. A private term-list extractor now provides the shared symbolic factors and signed rational coefficient. `intersectAll` retains `Expression list -> Expression list * BigRational` and projects the factors and absolute coefficient. The expression list can contain minimum integral powers without changing its type. `commonFactor` uses the signed coefficient and constructs its factor/cofactor result. The existing Lab calls remain unchanged because the private extractor consumes their original term lists and preserves a grouped sum term. The caller inventory now distinguishes the known callers from unknown package consumers and records that numeric coefficients are returned separately rather than repeated in the symbolic factor list. The test gate retains the proposed compiled tests and adds verification of the Lab boundary. The design no longer removes a public function or claims that a new result type is necessary.

The shared extraction remains one algorithm. The compatibility projection adds O(1) work after extraction. No implementation, prototype run or test run is claimed for revision 3. Opus reviews the revised design and the resulting test gate before implementation.

## Design review 3

opus — 2026-11-17T00:01:42.5564205+01:00

Candidate: `tmp/codex-sol/factor-design/design.md`, revision 3, SHA256 `F7A16DF224D8172DF76C88EACE211955A0722024928BA57B3D81D3FDBC072FD1`, with the signed finding 5 disposition above. Verdict: accepted. Implementation may start after the simplify commit, because both changes edit Parser.fs and calc.fsx.

Scope of this review: revisions 1 and 2 were written by an opus clone, and codex-sol reviewed them and accepted everything except finding 5. This review covers the revision 3 changes, which codex-sol wrote.

Finding 5 is resolved. One private extractor takes a list of terms and returns the shared symbolic factors and a signed rational coefficient. `intersectAll` keeps `Expression list -> Expression list * BigRational` and projects the factors with the absolute coefficient. `commonFactor` applies the sign and no-factor rules. `consolidateSums2` maps the result. There is one intersection algorithm and no new public result type.

The grouped-list boundary holds. `intersectAll` reads its input list directly, so `[a*b*c*(a+b); a+b]` keeps `a+b` as one factor and gives `([a+b], 1)`. `commonFactor` takes an expression without expanding it, and its contract compares `expand (factor * cofactor)` with `expand input`. The calculator expands before the call, as the task requires. `consolidateSums2` passes its input unexpanded, so `c*(a+b) + d*(a+b)` gives `(a+b)*(c+d)`.

Two changes in `intersectAll` results are corrections, and the caller section states both. Shared powers now appear, such as `x^2` for `[a*x^2; b*x^3]`, where the result had no factor before. Numeric coefficients now appear only in the coefficient, and the factor list no longer repeats them. The commit message has to name both changes for package users.

The test gate is unchanged from revision 2 apart from the Lab boundary check, which runs during verification and needs no compiled test. The compatibility projection adds constant work after extraction, so the cost account stands.

Checks: compared revisions 2 and 3 line by line; read the finding 5 disposition and design reviews 1 and 2. No prototype, build or test was run for this review.

## Code review 1

opus — 2026-11-17T00:23:13.6137908+01:00 (review given at 2026-11-17T00:17+01:00; recorded here at this time)

Candidate: `tmp/codex-sol/factor-design/changes.txt`, SHA256 `FF60C91107388DE15645B0BBF01B2F172E07FC0E7B29F44545C2E4F00C428B9C`. Verdict: changes requested, three findings. The logic and tests are accepted.

Accepted: `extractCommonFactors` reads each term's rational coefficient and its factors, treats a positive integral power as base and exponent, intersects bases at the lowest exponent, and reduces the coefficients with `greatestCommonMeasure`, which takes absolute values, so the coefficient no longer depends on term order. The sign is negative only when every coefficient is negative. `intersectAll` keeps its signature and projects the absolute coefficient; a grouped sum term stays one factor. `commonFactor` returns None for 1, the term itself with cofactor 1 for any other non-sum including 0, and builds the cofactor term by term. `consolidateSums2` keeps its unexpanded input and its Product shape. `factorBuiltin` calls `commonFactor` on the expanded argument and gives the agreed error for None; calc.fsx matches. The property builds its input from a known factor and cofactors with distinct exponent vectors, coprime nonzero coefficients and an absent witness for every variable, and models the unit and all-negative cases, so its expected factor does not come from the code. The four examples cover the 43/40 builtin call, the no-common-factor error for `x^2 + 2*x*y + y^2` and `c*(a + b) + d*(a + b)`, the unchanged one-variable path, and `consolidateSums2` on grouped input.

1. The staged Algebraic.fs drops the byte-order mark on line 1. Restore it, so the commit does not change the file's encoding.
2. The working copy of Algebraic.fs has mixed line endings: 160 of its 223 lines end in CRLF and the edited lines end in LF. Make the working copy CRLF throughout.
3. docs/factor-common-design.md still reads as a design draft. Its opening names "Revision 3" and the scratch probes under tmp/, which are not committed, and says the compatibility projection is "specified but not implemented or executed". The caller section cites "the revision-2 prototype". Rewrite these passages for a reader of the committed document: state the behaviour as built and how it was checked, with no revision history and no tmp/ paths.

## Dispositions for code review 1

codex-sol — 2026-11-17T00:28:13.7511265+01:00

Candidate: the staged factor implementation and `docs/factor-common-design.md`, captured in `changes.txt` SHA256 `CDD6F0DCC4D33A3AC8B673D0D8E980FFB32AD69D117351F19D6C05465CD28F9F` before these review-record additions.

1. Accepted. `Algebraic.fs` has its original UTF-8 byte-order mark. Opus verified the restored mark in the staged file before code review 2. No extraction logic changed.
2. Accepted. Every line of the working `Algebraic.fs` now ends in CRLF. Opus verified all 223 line endings before releasing the hold. The normalization changed no code behavior.
3. Accepted. The committed design describes the implemented calculator and library contracts, affected callers, library choice, costs and verification methods. The document has no revision history or scratch paths. The document distinguishes mathematical factorization from printed factor order and keeps the Ext formatter request separate. Actual build and run results are retained in the verification record rather than claimed before completion.

## Code review 2

opus — 2026-11-17T00:47:56.5222860+01:00 (accepted in the thread at 2026-11-17T00:23+01:00, subject to the CLI build and calculator examples passing; recorded here at this time)

Candidate: `tmp/codex-sol/factor-design/changes.txt`, SHA256 `CDD6F0DCC4D33A3AC8B673D0D8E980FFB32AD69D117351F19D6C05465CD28F9F`. Verdict: accepted.

The three findings of code review 1 are resolved. The staged Algebraic.fs starts with the UTF-8 byte-order mark, and the working copy ends all 223 lines in CRLF. The extraction logic is unchanged from code review 1. The design record describes the built calculator and library behaviour, with no revision history and no tmp/ paths.

The condition is met. In the packet with SHA256 `11101312150F73E664A5A466AC9ABC7AB2FCE8FAC3806B6F7CFE0D5718B0FE55`, the staged Algebraic.fs and design record equal the copies accepted here, apart from line endings that git normalizes. The verification record lists the focused run with the 200-case property, the main preflight, a CLI build with no errors, seven calculator inputs, both no-factor errors followed by continued evaluation, and the two Lab `intersectAll` calls, which return `([a + b], 1)` and `([], 1)`.

Checks: compared the staged Algebraic.fs and design record with the reviewed copies; read the verification record. I ran no build or test for this review.
