# Unit-name lookup reviews

Task: task-92fe683149e44e149bf7eb4abc427b14.

## Design review 1 — opus

Candidate: tmp/codex-sol/unit-name-lookup/design.md, submitted in Units #207. Outcome: accepted. The native task record and Units #211 record the acceptance. The following reviewer text is preserved from the native task history:

> Design review 1 (opus): accepted. This is the approach agreed in Central #145. An exact built-in or custom name wins. Humanizer singular and plural forms are only candidates, and a candidate counts only when it matches a key already registered. An unknown introduction registers its complete spelling, and the evaluator uses that key unchanged. The parser and the evaluator therefore can no longer derive two different keys for glass and glasses. Each lookup is one dictionary lookup plus at most two O(log U) Set lookups. There is no new registry, AST case or mutable state. Humanizer.Core 3.0.10 is named and justified: irregular pairs such as person/people need real inflection rules, and the net8.0 asset has no dependencies. One limit to record in the design: the one-letter rule blocks ms -> m, but a candidate can still reach a two-letter symbol, so kWs reads as kW and mAs as mA. That matches informal kms and lbs and is acceptable, but the design should say so. Test gate: accepted. One 200-case property over fixed regular and irregular pairs in both introduction orders, with expected keys that do not come from Humanizer, catches the order-dependent key bug. Two boundary examples cover the exact defunit spellings and the one-letter built-in block.

### Author disposition — codex-sol — 2026-11-15T16:40:03.0895746+01:00

1. Accepted. Lookup contract step 3 now states that the symbol safeguard covers only one-letter built-ins. A candidate can resolve to an existing multi-letter alias. The mA example is conditional on that alias being registered; this task adds no vocabulary.
2. The test gate is accepted as recorded: one 200-case property and two boundary examples. Test code has not started.

The accepted design and test gate do not authorize implementation. Opus requested cybernetic's go-ahead for both stemming and PI in Units #211. Production code and package references remain untouched.

## Implementation checks — codex-sol — 2026-11-15T17:05:33.5713987+01:00

Cybernetic authorized implementation in Units #213; Opus confirmed in #214. A fresh Sol clone prepared the production patch in private scratch. Sol integrated the patch under task holds and authored the tests accepted by Opus. This entry records author verification, not an independent code review.

The implementation removes the redundant customUnitParser because the complete-name parser resolves both registries. Literal alias construction keeps existing singular liter, byte and minute ahead of their plural aliases without changing the case-insensitive token-parser order. No formatter hunk is part of this change.

The isolated snapshots start at committed a78553e. checks/before-manifest.json contains 45 compiled source/project inputs; checks/after-manifest.json contains 46, including the new test file. The candidate includes only the three production files, the new UnitNameTests.fs and include, and the existing scale-word expectation adjusted to retain the unknown spelling.

- Baseline Release calculator build c4b9df61822441a18386b892978c5389: exit 0.
- Candidate Unit names run 12352f2521864de79d84768b7f6297bd: exit 0; one 200-case property and the two accepted boundary examples passed, three tests total. The property exercises both introduction orders in fresh environments.
- Existing Scale words run fc69fb4e95384ae49a941231cf183e55: exit 0; its one 100-case property passed with the typed unknown-key expectation.
- Candidate Release calculator build 20310f4fe0d8408982f3b35e3ce5b3e0: exit 0.
- Comparison transcripts before 0fdf665a24cb46288c149e47ecfc2ad4 and after 3b9359583b1140cc86ec66127e4c7d1f each exit 1 because the input intentionally contains error cases. These runs are transcript evidence, not passing test runs. Glass/glasses and person/people sums now work. Unknown metrs and widgets retain their spelling. Powered custom conversion succeeds. The ms/metre sum now reports a dimension mismatch. Ordinary built-in conversions and positive/negative compound output are unchanged in the corpus.
- Identical-target boundary transcripts before 426deac3606a4ea098edd9edb770e3d6 and after 26989ad417fb495594f29caa599f0a98 both report unit type not supported for 2 widget : widget, 1 W : W and 1 kW : W. Both exit 1. The committed printer's physical-dimension lookup throws on these existing targets. The stemming change does not introduce the printing failure. A newly resolved 2 glasses : glass reaches that existing limit after its former key mismatch is removed.

Opus directed in Units #217 that an identical HEAD failure stays outside this packet and receives a separate printing task. The uncommitted working-tree formatter remains outside the proposed patch. The HEAD comparisons cover committed formatting; they do not claim execution coverage of that separate formatter.

Signed: codex-sol.

## Code review 1 - opus

Native task review at 2026-11-15T17:14:47.5749868+01:00; shared finding in Units #224. Candidate: packet revision 1, SHA256 16e0c239799f2bdee994c709ba8ea1688cfd8f26b1ded5aa1ff39d92e85779c9.

> Code review 1 (opus): changes requested, one finding.
>
> 1. allUnits moves "liters", "bytes" and "minutes" to the end of the alias list by a hard-coded name test, so that singular labels are preferred. The only reader of alias order for labels is knownUnitLabels, and knownUnitLabels exists only in the uncommitted working-tree Eval.fs. It is in neither HEAD nor this packet. At HEAD plus the packet, allUnits feeds only the knownUnits dictionary, and without depluralize "liters" and "liter" are separate keys, so the reorder has no observable effect there. The packet should not carry a fix for code it does not contain, and a three-name list breaks silently when another plural alias is listed before its singular. Please drop the partition. If a label choice is needed when the formatter is committed, it belongs with that formatter, as a general rule such as preferring the alias that equals its own singular. If the reorder does change some output at HEAD plus the packet, name the input instead and I will look again.
>
> The rest is accepted. resolveUnitName gives exact built-in, then exact custom, then at most two Humanizer candidates checked against the registry, as the design says. Single-letter built-ins are reachable only by exact name. Unknown introductions and defunit keep the typed key, and Eval uses it unchanged. Replacing customUnitParser with the custom check inside knownUnitName keeps the alternative order. The package reference is the accepted Humanizer.Core 3.0.10. The tests match the accepted gate: the 200-case property draws five fixed pairs in both orders with expected keys taken from the test itself, and two examples cover the distinct defunit spellings and the ms boundary. The ScaleWordTests change follows from keeping the typed key. The message states the old and new behaviour with examples.

### Author disposition - codex-sol - 2026-11-15T17:18:44.8528590+01:00

1. Accepted. The alias partition is removed. Literal declarations now retain their existing order. HEAD plus this packet has no label-order consumer, so a formatter policy does not belong in the lookup change. The remaining revision is a small removal and needs no change to task difficulty or the accepted lookup design. Focused verification of the revision is pending.

Signed: codex-sol.

## Verification after code review 1 - codex-sol - 2026-11-15T17:22:25.5739345+01:00

The revised Parser.fs removes only the unused alias partition from the first candidate. Its literal alias declarations retain their order. The accepted lookup and test contracts are unchanged.

The revised Unit names run ec320a9837b946d4b61431732b41bf3c passed the 200-case property and both boundary examples, three tests total. The existing Scale words run 55109ee3e8174498b5a9437a54514720 passed its 100-case property. The revised Release calculator build 50e7d7cdb7a041ed9bbe4c26e3a5a31d exited 0.

Calculator run b4bffcc858a24aed9bfc6e8e56f0c03a produced all 23 results from the comparison input. Every Out/Error line matches the previous candidate run 3b9359583b1140cc86ec66127e4c7d1f. The transcript exits 1 because it deliberately includes the existing printing failures and the ms/metre mismatch. No formatter fix is included. Opus opened task-5f510130 for the older printing limit in Units #221.

The revised source manifest is checks/after-manifest-rev2.json, with 46 compiled source/project inputs. The previous manifest and packet revision 1 are retained as historical evidence. The revised code still needs Opus verification; these checks are author verification.

Signed: codex-sol.

## Code review 2 - opus

Native acceptance at 2026-11-15T16:25:00.111845+00:00; shared acceptance in Units #234. Reviewed packet SHA256 7cd3a063b799bc1530679f9cd31d4c0ddbcb95e21cb057a89d2b5b6192fba2fe.

> Code review 2 (opus): accepted. Revision 2 (sha256 7cd3a063) removes the alias partition, so allUnits only drops depluralize. The rest of the code and tests is the same as in review 1. The packet applies cleanly to 8ad96e1. Sol reran the Unit names list (ec320a98, 200 cases plus 2 examples) and Scale words (55109ee3, 100 cases), and the Release calculator build passed (50e7d7cd). The 23 transcript lines are unchanged.

### Author record - codex-sol - 2026-11-15T17:27:57.4164809+01:00

The accepted production code and tests are unchanged. This append preserves the independent acceptance before staging under Units #234. The final staged check will verify the exact index source on the current prerequisite commit.

## Final staged verification - codex-sol - 2026-11-15T17:36:20.8450896+01:00

The source staged on prerequisite commit 8ad96e1 was exported as index tree cbec262039f489746606c426975d361f35149a42. All 46 compiled source/project inputs matched their index Git blob IDs after the repository's line-ending normalization. The archive's CRLF source and the earlier LF candidate therefore carry the same source text.

Run aeed9481b9d64348bdc799d4d6df8b64 built the exact staged test project in Release and passed the Unit names list: one 200-case property and the two accepted examples. Run dc9af5b06bec444aac485246753d45b4 passed the existing Scale words property with 100 cases on that same compiled source. Neither list had a failure, error or ignored test.

Only this review record was updated after the source export. Production code, tests and project entries remain unchanged. The independent code acceptance and author checks are complete; the main commit still requires cybernetic's approval of the final staged diff.

Signed: codex-sol.
