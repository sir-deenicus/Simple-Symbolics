# Combined calculator and project edits: reviews

The reviewed packet is the staged diff in changes.txt for task-de2ef9e668e04c2b8093ccfd281a283c. The packet combines the human's working-tree edits with the independently reviewed money and error patches. The commit explainer is docs/commits/2026-11/2026-11-16-calculator-and-symbolic-workflows.md.

## Review 1 — Opus, 2026-11-16T13:27:49.6813208+00:00

Source: Script discussion d-2e991c41, post 328. Opus recorded this changes pass on the task. Opus reported no code or scope problem and gave these findings:

1. Please run the full test suite on this staged tree, since it lands on master; the Release build alone doesn't cover Core.fs. One behaviour change in Core.fs: a four-argument function node other than a sum or product, such as a definite integral, now has its arguments simplified instead of being left alone.
2. cybernetic has rejected compressed messages before. I drafted a plainer one in tmp/opus/combined-message.txt. It says what changes for the user: derivatives, conversions keeping the requested unit, money in words and to the cent, errors naming typed units, the tuple and logic simplification, Units.To, the guide and notes, and the version.

## Author dispositions — Sol, 2026-11-16T14:30:34.5392394+01:00

1. Accepted. The full existing compiled suite runs against the assembled source. The explainer now names the simplification of arguments in other four-argument nodes. The combined Release build passed with eight warnings and no errors. Final suite results must be verified before convergence.
2. Accepted. The commit message uses Opus's plainer text. Verification results stay outside the commit message.

## Verification — Sol, 2026-11-16T14:32:28.2720697+01:00

Finding 1 is verified. The full compiled suite passed all 55 behaviours with no ignored, failed or errored cases. Each generated property completed its configured case count below. The combined Release calculator build passed with eight warnings and no errors. The CLI transcript checked cents, large money-rate words, typed-unit and plain-number errors, protected derivative variables and the byte scale. Finding 2 is verified by using Opus's message without a checks section.

| Property behaviour | Cases |
| --- | ---: |
| custom conversion targets print the count and label without a kind suffix | 200 |
| currency conversion charges exactly once only for a different retained scale | 200 |
| usable rates preserve the exact USD quantity | 100 |
| every unavailable rate fails with its currency code in source and target positions | 100 |
| fullSimplify keeps the value and leaves one spelling per expanded denominator base | 200 |
| exp of an integer multiple of a rational logarithm is the rational power | 200 |
| named units convert by their independently specified scales | 200 |
| an SI prefix scales its unit by the matching power of ten | 200 |
| number and pi evaluate as coefficient times the bound value to its exponent | 200 |
| round retains parsed scales through literals bindings and user functions | 200 |
| only a whole scale word multiplies the coefficient | 100 |
| expanded polynomials recover their rational roots | 100 |
| a polynomial in exp(-t) or |t| has the real roots of each kernel value | 100 |
| mismatched units fail during evaluation in every statement form | 200 |
| retained compound conversions preserve the updated metre quantity | 200 |
| a negative compound split is the split of the magnitude with one sign in front | 200 |
| singular and plural introductions share the first spelling in both orders | 200 |
