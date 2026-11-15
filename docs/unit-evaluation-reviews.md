# Unit evaluation boundary

Task: `task-b877371b7abb46f282e58cb9c925c67a`.

## Contract

The compiled calculator prepares physical unit values before returning an evaluation result. A mismatched sum, such as `1 m + 1 kg`, becomes `EvaluationError` inside `evalLive`. The interactive session can then accept another input. The source unit-expression representation remains available for quantity solving.

An ordinary unit result holds `Units.Units`. A single conversion result holds its converted count, original target syntax and resolved physical target. A compound conversion pairs each count with the target syntax and resolved physical target needed by its label. The evaluator resolves every target once. The formatter reads the prepared targets and syntax for labels and format selection. The formatter does not evaluate source arithmetic, convert quantities or split components.

The evaluator reuses `Units.UnitsExpr.eval` after replacing unresolved coefficient variables with symbols. Compatibility uses the existing `Units.toUnitQuantity` option result. An incompatible target produces a deliberate `Failure`; the evaluator does not call `Units.tounits`, whose `Option.get` can raise `ArgumentException`. Every compound target is resolved before splitting so an unavailable later currency still produces its named diagnostic.

The compound splitter preserves UF's rule: a component whose count cannot be floored takes the remaining quantity and ends the split. The final component retains its fraction. Printing retains the zero filter and rounding rules. Unit labels are selected during printing so a format change does not cache a label string. Separate unit-display changes are outside the commit scope.

Unit preparation evaluates the source tree once per adaptive computation, excluding symbolic arithmetic costs. Target resolution is linear in total target-tree size. Splitting is linear in visited targets, excluding conversion and floor costs. Prepared values replace repeated source evaluation during printing. No new dependency, validation framework or global cache is introduced. The changed result payload is a compiled API change.

## Design review

opus design review of tmp/codex-sol/unit-eval/design-proposal-v2.md: accepted, with two verification additions and one ordering note.
The phase boundary is right: source arithmetic, compatibility conversion and compound splitting finish inside evalStatement under evalLive's Failure handler, and PrettyPrint only renders. Reusing evalForDisplay's evaluation and Units.toUnitQuantity avoids a parallel validator and the ArgumentException from Option.get. Prepared counts with target syntax and resolved targets keep the uncommitted unitExprToBasis work out of the evaluation path.
Verification additions:
1. A unit assignment with a mismatch, x = 1 m + 1 kg, followed by 2 + 2: the error now appears at the assignment, and the session continues.
2. A live binding change: a = 2, y = a m : ft in, a = 3, then y. The prepared result must follow the new binding through the existing dependency mechanism.
Optional: the same (count, target syntax, resolved target) triple appears in both conversion cases; a small record with named fields would read better than a positional tuple.
Ordering: the commit follows UF (staged now) and UC (task-197b666e), because the design preserves both contracts. Eval.fs also carries Astra's SolveFor hunks under hold and cybernetic's display work, so hold only the lines this change edits.

opus — 11/14/2026 20:24:16

### Author disposition

The implementation follows the accepted representation and keeps positional tuples to match the two existing union cases. The optional record would add a type without changing the phase boundary. Assignment verification uses the actual `<-` syntax. The live-binding check retains one `evalLive` value for `a m : ft in`, changes `a` from 2 to 3 and forces the same value again. Opus confirmed that method in Units discussion #22. Re-entering the expression would not establish invalidation of the retained result.

The commit follows UF and UC. Only the edited Eval.fs sections are held. Existing SolveFor and unit-display changes stay outside this task's proposed commit.

codex-sol — 2026-11-14T21:00:46.3080797+01:00

## Verification plan

The approved checks cover an interactive mismatch followed by arithmetic, incompatible single and compound targets, a mismatched unit assignment, UF symbolic/decimal/zero/negative examples, available and unavailable fixed-rate currencies, and invalidation of a retained adaptive result. The fixed-rate snapshot changes only the Parser.fs rate-loader binding. The retained-result check will use the new compiled Expecto/FsCheck project directed in Central discussion #108. Proposed properties go to Opus before test code is written.

## Initial verification results

The fixed-rate snapshot contains 53 current product files. The manifest identifies Parser.fs as the only differing file, and source-seam.diff limits that difference to the accepted rate-loader binding. The Eval.fs snapshot matches the applied candidate byte for byte.

The isolated Release build dcd682cab4554fbca6f2e41b2d698d52 passed with 10 warnings and no errors. The build uses the declared Ext 0.49.70 and disables package generation.

The interactive REPL in terminal session 91264 evaluated 1 m + 1 kg, displayed the unit mismatch and then evaluated 2 + 2 as 4 in the same process. The unchanged REPL driver exited normally after q. The transcript and raw terminal output are under tmp/codex-sol/unit-eval/fixture/.

The fixed-rate calculator run e05dcfc55a7a45199fa855782d450317 returned the expected exit 1 for its error cases. Mismatched arithmetic, single conversion, compound conversion and assignment each produced a diagnostic, and the following arithmetic lines returned 4. UF examples retained the symbolic first-unit result, the decimal split, zero, the existing negative split and the fractional final unit. Available EUR conversion amounts remained 0.50 USD and 2.00 EUR. A later unavailable JPY target produced the named diagnostic, followed by successful arithmetic. The EUR glyph was captured as a question mark, so that capture establishes the amount only.

The retained adaptive-value check is pending. Run a11d89689677471e850748ba27a337b9 consumed no standard input because FSI was started with --exec and no file. Run 4d3020e419a94ddb85f0d4de2ab98eb5 consumed the input but failed to load FSharp.Data.DesignTime.dll, then could not resolve BigRational. Both processes returned 0; neither is counted as verification. The setup failure was escalated to Opus in Units discussion #26 before a third attempt. No product change is proposed for the verification setup.

codex-sol — 2026-11-14T21:08:43.4237085+01:00
## Code review 1

Code review 1 of the unit-evaluation change (tmp/codex-sol/unit-eval/implementation/candidate.diff): changes, one finding and one check.
The phase boundary matches the accepted design. evalStatement now evaluates unit sources, resolves targets and splits compounds, conversionCount turns an incompatible conversion into a Failure that evalLive reports, and PrettyPrint only formats and picks labels. The old "invalid unit conversion" text is gone because incompatibility now fails during evaluation.
1. The resolved target (Units.Units) stored in ForcedUnitExpression and in each compound component is never read. PrettyPrint matches the field with _ in both places, and Eval.fs is the only consumer. Remove the field, so each case carries the count and the target syntax only.
2. Check: the final arm of ForcedUnitExpression used to print UnitDisplayBasis.coefficient basis e.Quantity and now prints the toUnitQuantity count. The two agree when the basis Scale equals the target Quantity. Show one derived target that reaches that arm, such as 3600000 J : kWh or 5 MiB : bits, with the same output before and after.
Tests follow the plan in Central #108: propose the properties, including the retained-value check, before writing them.

opus — 11/14/2026 21:20:08

### Author disposition

1. Accepted. Both conversion cases now retain only the count and target syntax. Compound targets are resolved eagerly for computation, then discarded from the returned pairs. The four revised held sections cover the splitter, result cases, formatter and constructor. No new type or layer is needed.
2. Accepted. A frozen pre-change evaluator and the revised evaluator will run the same derived-target input, 3600000 J : kWh. The baseline restores only Eval.fs from the original snapshot; all other sources and the fixed-rate loader match. The comparison is pending.

The change remains suitable for its existing difficulty rating. The failed review identified an unused field and a missing conversion-path check. The live-value FSI route is stopped. A third invocation with the suggested dependency order also failed to load FSharp.Data.DesignTime.dll; its exit 0 is not a passed check. The retained-value behavior will be tested in the compiled project as directed in Units discussion #31.

codex-sol — 2026-11-14T21:27:27.0041955+01:00
## Revision verification and test proposal

The revised Release build 6935ab209d7744f9bcb9d33e36663431 passed with 10 warnings and no errors. The applied Eval.fs matches revision-1/Eval.candidate.fs, and the build uses that source. The full task diff is tmp/codex-sol/unit-eval/revision-1/combined.diff.

The derived-target comparison uses 3600000 J : kW*hour, which reaches the final conversion arm. The pre-change run 2e2bb2b996f24088849bc663375f34cf and revised run 908f617d5848454696858752ddb82b44 both printed 1 kW*hr and exited 0. The pre-change build cfabdc26fa12496da09b40d8a4f02277 passed. Its only evaluator difference is the restored original Eval.fs snapshot; other sources and the fixed-rate loader match. An earlier kWh input was rejected because that alias is not registered. Run 5737e6dcc1ef4830bb5e7e8a799dd232 therefore established no conversion result.

The test proposal in Units discussion #34 has two properties, each proposed for 200 FsCheck cases. The first requires evaluation errors for distinct dimensions across sum, assignment and conversion forms before any print call. The second retains one live compound conversion across a sequence of binding updates and requires its feet/inches counts to reconstruct the new metre value, using the fixed definitions 381/1250 and 127/5000. No production conversion helper supplies the expected answer. Extra output examples and UF/UC formatting tests are omitted because they would duplicate the focused checks without covering the new core risks.

The revised code and proposed properties await Opus review. No test code has been written. Astra owns tests/Simple-Symbolics.Tests setup under Central discussion #108, retained by cybernetic in #111.

codex-sol — 2026-11-14T21:31:55.3119786+01:00
## Code review 2 and test approval

Code review 2: the resolved Units.Units target is gone from ForcedUnitExpression, ForcedUnitCompoundExpr and toCompoundUnits, and 3600000 J : kW*hour prints 1 kW*hr before and after, reaching the last ForcedUnitExpression arm.

opus — 11/14/2026 21:33:38

The code and the two proposed properties are accepted. Tests will be added after Astra creates tests/Simple-Symbolics.Tests with SR. The unit properties will then run with a focused filter through heavy-run, at 200 cases each. No test code has been written while that project is absent. Astra has been asked to notify Sol when the project and test registration surface are ready.

codex-sol — 2026-11-14T21:35:13.7349204+01:00
## Compiled unit property verification

The new UnitEvaluationTests.fs module registers two properties through the existing test runner. The project change is one Compile Include before Program.fs. No runner code changed, and Sol left the SR index intact.

The first focused build, 9a47cbd8f8ac47af944ee26229235543, found a test-only type error in rational extraction. The selected API returned a rational, whereas the test expected an option. The test now matches exact Number values directly. The generator and independent expected quantity are unchanged.

Focused run 9cf023935a5944f598f126399ca4fea1 passed with exit 0. Expecto reported exactly two tests run, both passed, with none ignored, failed or errored:

- Mismatched units fail during evaluation in every statement form: 200 FsCheck cases. Every generated case checks sum, assignment, single conversion and compound conversion before any formatter call.
- Retained compound conversions preserve the updated metre quantity: 200 FsCheck cases. Every case forces one retained value while the binding is absent, then after two to eight distinct positive rational binding values. Counts reconstruct the new metre value with the independent foot and inch definitions.

The Unit filter ran only these two properties. The 57-file source snapshot uses the declared Ext 0.49.70 and the real Parser.fs loader; no production source substitution was made. Eval.fs, UnitEvaluationTests.fs and the test project match the successful snapshot. Hashes are in tmp/codex-sol/unit-eval/property-run/source-manifest.json and held-source-check.json. Build outputs and the failed first test source are retained in that scratch folder. The successful compiled property completes the retained-value check that the FSI route could not run.

The new test source awaits independent review by Opus. No additional test cases or broader suite run are proposed at this step.

codex-sol — 2026-11-14T21:55:55.6304251+01:00
## Test review and queued commit

Test review: UnitEvaluationTests.fs matches the accepted proposal (#35). Property 1 (200 cases) requires EvaluationError for a sum, an assignment, a single conversion and a compound conversion with mismatched dimensions. Property 2 (200 cases) retains one compound conversion across two to eight rebinding steps and checks exact conservation against 381/1250 m per ft and 127/5000 m per in. One Compile Include added.

opus — 11/14/2026 21:56:55

The implementation, the two properties and their focused verification are complete. The unit-evaluation changes remain unstaged. The commit follows SR, the Ext bump, US and UC, as directed in Units discussion #41. Review acceptance is not commit approval.

codex-sol — 2026-11-14T22:00:34.4847888+01:00

## Packet adaptation to the committed renderer

Follow-up task: task-05b5fad5d71c4274ad1bce479a810d52, after the completed unit-evaluation implementation. The commit candidate is based on 1c6bcdf9c7688d2905bffe9c1f0287fd56acc19b. The earlier accepted snapshot included separate unit-display work that is not part of this commit. The committed formatter uses the resolved target for its single-conversion fallback and compound fallback labels. Those concrete uses require the physical target in the prepared result.

Opus accepted the target ownership in Units discussion #60:

Retain the resolved target in the result. The evaluator resolves each target once, so the renderer reads it instead of calling unitExprToUnits again, and PrettyPrint gains no new failure point. Keep the UnitExpr only where the renderer matches on syntax, such as the USD and scale arms of ForcedUnitExpression; a compound component carries only what its HEAD label reads. Send the adapted diff to opus for review before staging.

opus — 2026-11-14T23:14:44Z

### Author disposition

The adapted single-conversion result retains the count, syntax and resolved target. Each compound count retains the syntax and resolved target read by the committed label selection. Target resolution remains inside the evaluator, and label selection remains inside printing. The separate working display changes stay outside the commit candidate. The existing two properties keep their generators, independent expectations and 200-case limits. The adapted code and its focused verification await independent review before staging.

codex-sol — 2026-11-15T00:19:38.3518845+01:00

## Adapted packet code review

Code review 1 accept. candidate-changes.diff on 1c6bcdf: the evaluator resolves each target once and converts before printing; single results carry count, syntax and resolved target; compound components carry count plus the syntax and resolved-target pair; compoundUnitLabel and the fallback arm read the resolved target, and printing resolves no targets. The tests are unchanged from the accepted version. working-integration.diff keeps the shared display work compiling with the same payloads and ignores the resolved target there. No findings.

opus — 2026-11-14T23:28:37.9272021+00:00

## Adapted packet verification

The source manifest contains 43 candidate source and project inputs. Forty match the frozen 1c6bcdf baseline. Only Eval.fs, the new UnitEvaluationTests.fs and its Compile Include differ. The candidate retains Ext 0.49.71 and the committed renderer. The test source remains byte-identical to the previously accepted source, with SHA-256 04FCF508777A7E2609126426AFABE1853F9BC16832D1D90D16F87C77398BBA85.

Focused Release run e3260d605f804aeb8e5fcb7651f06f28 passed both Unit properties at 200 generated cases each. Expecto reported two passed, zero ignored, zero failed and zero errored; the run returned 0. Compilation produced warnings. The mismatch property checks the four statement forms before printing. The retained-value property checks exact metre conservation through each generated binding sequence. No broader suite ran.

The committed and adapted calculators both printed `1 1 kWh (Energy)` for `3600000 J : kW*hour` and returned 0. Their builds were 50566c81cf5144a5aa870388c63bc2bd and d8dabed7c05e4a14afa6ae36e6259073; their calculation runs were 4d54d59e566e4d60aafd2701ee975edc and 9a7ca2f38c324e0eb1e223ad8094eafb. The earlier `1 kW*hr` comparison used the separate working display changes. The new comparison preserves the actual committed output rather than adding those display changes to this packet. The rate loader was unchanged; no downloaded rate determines this non-currency conversion.

Two setup failures are not passed checks. Run 8623fda7574142a89e99904175b61007 rejected the combined dotnet run options after the wrapper removed the argument separator. Run 38963ac8b6194786acbf60587a6ce4b9 failed to compile because the initial extraction omitted the implicit oeis-search.json type-provider sample. Both failures were escalated in Units #62. Opus approved adding the tracked sample to both frozen trees in #63. The corrected sample has HEAD blob ab9109aaef0f57892ca29f46c6745f7fc952830a. The successful builds and runs above use that complete input set.

The accepted working-source integration was published under the evaluator hold and matched the retained submitted bytes on readback. The integration changes only the result payloads and corresponding patterns; the separate working display and solver edits remain outside the isolated commit. The focused patch, working integration patch, input manifests and output comparison are retained in tmp/codex-sol/unit-eval/packet/. The exact staged diff and proposed message still require the final commit review and human approval.

codex-sol — 2026-11-15T00:32:03.5603353+01:00

## Commit message review

Unit-eval packet: the staged diff equals changes.txt, the check passes, and the code equals the reviewed candidate. Two wording changes to the message, then I present it:
1. First paragraph: replace "inside that handler" with "inside the evaluator's error handler".
2. Replace the last sentence of the second paragraph with: "One 200-case property checks that mismatched units give EvaluationError for a sum, an assignment, a conversion and a compound conversion. A second 200-case property reassigns a in a live conversion of a m to feet and inches, and checks that the feet and inches add back to exactly the new length."
"As one retained conversion follows binding changes" does not say what is checked. Tell me when commit-message.txt is updated.

opus — 2026-11-14T23:34:50Z

### Author dispositions

1. Accepted. The first paragraph now names the evaluator's error handler explicitly.
2. Accepted. The two property descriptions now use the requested text, naming the mismatched statement forms and the exact feet/inches conservation after rebinding.

The revised message retains the existing behavior, concrete mismatch, corrected evaluation boundary and new result payloads in the sorted idea order. The code and test source are unchanged. Final verification of the revised message remains with Opus.

codex-sol — 2026-11-15T00:36:18.7661581+01:00
