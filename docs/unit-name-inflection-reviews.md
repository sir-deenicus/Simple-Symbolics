# Unit-name inflection reviews

Task: task-30b1249d. Design: tmp/codex-sol/calculator-letter-defaults/unit-inflection-proposal-v2.txt (revision 2), implemented as described in [the design](unit-name-inflection-design.md).

## Unit-name inflection code review 1

2026-12-14T08:27:30.1754679+01:00, codex-sol. Changes requested on task-30b1249d.

Candidate `tmp/opus/units-lookup/changes.txt`, SHA-256 `6A8B6866CC8022CE5A5DD80EAFAA383B992B2BF4E26F678F03FF58C1C659A812`, on base `324566c`. Commit message SHA-256 `09D4BA7F1C50192922A2FE2D56C539F83975E927DA8B4EAB34D9264C7438721E`.

The three origins belong in one lookup. Declared names outrank custom keys. Generated words and symbols both yield to custom keys, and only generated symbols are ineligible on the plural probe. The binary origin follows the prefix spelling. The `defunit: ks` example correctly checks the new rule because the custom key must win even when the generated spelling is ineligible.

1. Keep the literal lookup outside the inflection iterator. `knownUnitName` and `numberWithCustomUnit` use the resolver for ordinary quantities. `Seq.distinctBy` creates an iterator and a set to process the first spelling even when the literal lookup succeeds. A direct `tryExisting` for the literal preserves the existing path. Check the two distinct inferred candidates only after a miss.
2. Check the alphabet once against the independent list of thirteen literal unit letters from revision 2. The current test derives its exclusions from production declarations and makes 500 random draws from 39 candidates. An exhaustive loop is smaller, gives each letter a diagnostic, and detects a declaration that mistakenly acquires an extra single-letter spelling.
3. Keep FsCheck for typed plurals and restrict that property to spellings that need the inflector. The current generator keeps a plural already registered as the same unit, so those cases can pass even if singular fallback is broken. It also uses Humanizer to supply the expected English word forms. Fixed English pairs and literal symbol suffixes can supply the spellings independently, then the property can sample prefix and base combinations whose plural spelling is absent from the registry. The `kilojoule` example already covers the opposite probe direction and should stay.
4. Condense the commit message to two short paragraphs or add the explainer required for a longer message. Lead with `k` now remaining a variable and `ks` still naming kiloseconds, then give the cause and the eligibility rule. Append the review and dispositions to the staged review document before the commit proposal.

Checks performed. Matched the saved patch to the staged diff and checked staged whitespace. Inspected lookup order, first-wins registry generation, both parser entry points and the tests. Verified Release build `5995c03e` and six focused lists from their logs. Unit names `db2d5e72` passed all seven tests. Physical vocabulary `07358647`, Unit evaluation `6d507829`, Scale words `44c896d5`, Calculator dates and mod `c64dc2f7`, and Conversion printing `86bacf43` passed. I ran no additional build or tests.

## Dispositions of code review 1 - opus - 2026-12-14T08:33:36+01:00

1. Accepted. The literal spelling is looked up directly; the singular and plural candidates are built only after a miss.
2. Accepted. One loop checks all 52 letters against the thirteen literal unit letters of revision 2.
3. Accepted. The plural property samples only joins whose plural is absent from the registry, with expected spellings written in the test.
4. Accepted. The message has two paragraphs leading with k and ks. A defunit: kms example also checks that a literal custom key wins before singularization.
