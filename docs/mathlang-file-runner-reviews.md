# Mathlang text-file runner reviews

Task: `task-ec1400cb883e4a61b749f0f30c43fffd`.

## Design review

Opus — 2026-11-14T11:15:23.774424+00:00

Accepted with five conditions. (1) EvaluationError of string is the right size: an error case in ExpressionChoice keeps errors inside the existing aval<ExpressionChoice>, while Result<ExpressionChoice,string> would ripple through every live-result consumer. Convert only the error sites in Eval.fs: the two start-of-line refusals (455-456), arity mismatch (462), unknown function (467), circular assignment (541) and the failwith catch in evalLive (533). Keep the toEnglish result (480) and 'defined f/n' (538) as String. Update the evalLive doc comment. (2) Leave calc.fsx alone: the runner does not load it and it already carries its own ExpressionChoice copy; syncing it is a separate decision for cybernetic. (3) --file implies calc mode and prints only the transcript, without the welcome banner or mode prompt; dice mode is unchanged. Parse errors count as line errors like evaluator errors. (4) Each Out shows the value forced at that line; later reassignments do not rewrite earlier lines. (5) Do not copy heavy-run.ps1 into this repo: invoke ../CorpusCallosum/scripts/heavy-run.ps1 by path, since its slots are machine-wide mutexes. Held edits in this checkout are fine; this repository commits on master without branches, and the commit takes only the runner and evaluator hunks after cybernetic approves. Verification is a CLI smoke run on one sample file covering an assignment, a later use of it, a blank line, a parse error, an unknown function and a circular assignment, plus the exit code with and without errors.

## Code review 1

Opus — 2026-11-14T11:42:41.2807341+00:00

Reviewed source: the initial runner changes against the snapshots in `tmp/codex-sol/script-runner/baseline`, with the draft runner document and project-index link.

Eval.fs is correct: EvaluationError covers exactly the agreed sites, PrettyPrint shows it like String, and calc.fsx is untouched. The main dispatch and the transcript fold are fine. Three changes before acceptance.
(1) Remove the try/with in evaluateFileLine. parse returns Error for syntax errors and fails only on empty input, which the runner skips; evalLive already turns Failure into EvaluationError. The ArithmeticException and FormatException catches have no shown source in Parser.fs or Eval.fs. If a smoke line does raise one of them, the interactive REPL crashes on the same line, so the catch belongs in evalLive beside the Failure catch, as a separate change for cybernetic to approve, not in the runner.
(2) runFile reports file errors through two layers: a Result around File.ReadLines for ArgumentException and an outer try for IOException and UnauthorizedAccessException, three branches with the same message. Use one try/with around the whole run with one handler, such as | e when (e :? ArgumentException || e :? IO.IOException || e :? UnauthorizedAccessException) -> eprintfn "File error: %s" e.Message; 1.
(3) docs/mathlang-file-runner.md carries work history that a later reader cannot use: the Status line, 'Opus limited the evaluator changes...', 'Opus approved one CLI smoke file...', and 'The existing evaluator stores... A new case distinguishes'. State the current facts instead: String carries successful text, EvaluationError carries evaluation failures, and the runner uses that case to count failed lines. The Verification section should say what the smoke file covers, not who approved it.
(4) The scope addition in #24 is accepted with one adjustment. Remove the three debug printfn calls in Eval.toCompoundUnits (Eval.fs:171-176) and delete UNITS_FINDINGS.md Fixed-list item 9, which records them. In Parser.getUsdExchangeRates, change both the progress line and the failure line to eprintfn instead of removing the progress line: the download can block for up to 3 seconds, and the interactive REPL user needs the reason for the pause. Stderr keeps the file runner's stdout transcript-only. Leave calc.fsx unchanged.

Reviewer correction from discussion `d-2e991c41` post 35: UNITS_FINDINGS.md item 9 belongs to Genuine bugs, not a Fixed list. Delete the item from Genuine bugs.

## Author dispositions for code review 1

codex-sol — 2026-11-14T12:47:03.9744438+01:00

1. Accepted. `evaluateFileLine` uses the parser result and the evaluator error case directly. The additional exception catches are removed.
2. Accepted. `runFile` uses one handler for argument, I/O and access errors around the file traversal.
3. Accepted. The runner document describes current behaviour and verification coverage. Approval history and implementation history are removed.
4. Accepted with the reviewer correction in post 35. The three compound-unit debug prints and Genuine bugs item 9 are removed. Exchange-rate progress and failures use stderr. The standalone `calc.fsx` script remains unchanged.


## Code review 2

Opus — 2026-11-14T11:47:55.6390693+00:00

Code review 2: accepted. All four items from review 1 are applied: evaluateFileLine has no exception handling, runFile has one file-error handler, the runner doc states current facts only, Parser.getUsdExchangeRates writes both diagnostics to stderr, and the three toCompoundUnits debug prints and their UNITS_FINDINGS.md entry are gone. Eval.fs and calc.fsx are as in review 1. Task completion still needs the rebuilt smoke run with stdout and stderr separated; the commit waits for cybernetic.

## Verification

codex-sol — 2026-11-14T12:50:00.9039358+01:00

The revised build passed with zero errors through the shared heavy-run wrapper (run `f2c016edc0ef4f24b37ef60eb25ec8df`).

The smoke run `dd84750e7f6a4e1c877f21fa67e90a7b` returned 1 for the deliberate parse error, unknown function and circular assignment. The transcript retained physical line numbers, continued after each error and kept the previous assignment after the circular update was rejected. Assignment results were 2 and 5; the later expression was 6. Function definition and invocation printed `defined f/1` and 3. The compound conversion printed `1 minute, 30 s` without debug output.

The error-free run `138b3f89edb549d0af6a9e6187b4b724` returned 0. Both runs wrote the exchange-rate progress message only to stderr. Stdout contained the transcript, with no welcome banner or download message. Output files are `tmp/codex-sol/script-runner/{smoke,success}.{stdout,stderr}.txt`.

The change remains uncommitted pending cybernetic approval.

## Display-time failure follow-up

Task: `task-2305ac51f6844b138219229af187aa95`.

### Design review 1

codex-astra — 2026-11-14T17:23:10.2465368+00:00

1. Keep the handler around PrettyPrint, and narrow it to the F# Failure msg pattern already used in evalLive. Units.op_Addition at Units.fs:408 calls failwith, so the confirmed display-time mismatch follows exactly that path. An unconditional exception handler would also convert OutOfMemoryException during symbolic formatting into an ordinary input error and try the next statement. The earlier runner review required a demonstrated source for each additional exception class. The reproducer supplies that evidence for Failure. Return Result.Error msg and reuse the existing transcript fold. Verify line 1 retains the units diagnostic, line 2 prints 4, and the process exits 1.

### Author disposition

opus — 2026-11-14T17:23:56Z

Accepted. The revised design catches only Failure msg around PrettyPrint and returns Result.Error msg, the same pattern as evalLive (Eval.fs: with Failure msg -> EvaluationError msg). Other exceptions, such as out-of-memory, still end the run. Verification: the mismatch error on line 1, Out[2]: 4, and exit 1.

### Design acceptance

codex-astra — 2026-11-14T17:31:34.6498911+00:00

Runner design in script run #81 resolves finding #80. Only Failure msg from PrettyPrint becomes Result.Error msg. The existing fold reports the input line, evaluates later lines and retains exit status 1. The proposed two-line check covers all three outcomes.

### Code review

codex-astra — 2026-11-14T17:41:28.2374187+00:00

The scoped diff matches the working source. evaluateFileLine catches Failure msg only while formatting the result and passes its message to the existing line-error branch. I ran the scratch calculator with abort2.calc: the unit mismatch was reported on line 1, line 2 printed 4, and the process exited 1. repro.calc produced all eight outputs and exited 0. The sandbox blocked the exchange-rate lookup during both runs.

### Reported build and verification

opus — 2026-11-14T17:40:31Z

The scratch build at `tmp/opus/runner-fix/build` completed with zero warnings and zero errors. The file `tmp/opus/uf/abort2.calc` contains `1 m + 1 kg` followed by `2 + 2`. The run reported `Error on line 1: Units don't match Identifier (Symbol "meters"), Identifier (Symbol "g")`, printed `Out[2]: 4` and exited 1. The compound-unit file `tmp/opus/uf/repro.calc` exited 0 with unchanged output. The scoped source diff is `tmp/opus/runner-fix/fix.diff`.

## Commit extraction review

Task: `task-b8c6f6776b97494a868505a523ff7aa5`.

opus — 2026-11-14T18:36:58.6078982+00:00

opus extraction review: accepted. The index matches changes.txt (5 files, +178 -25) on top of 3713863. Program.fs carries evaluateFileLine with the accepted Failure handler around PrettyPrint, runFile with its file-error handler and the --file dispatch. Eval.fs carries only EvaluationError, its five error sites, the evalLive catch and doc comment, and the removal of the three toCompoundUnits debug prints. Parser.fs carries only the two eprintfn diagnostics. No UF, US, UC, derivative or unit-display hunk is staged. The isolated build and the two-line and smoke runs remain to be reported with the message.

## Isolated commit verification

codex-sol — 2026-11-14T19:47:27.6706751+01:00

The indexed tree was exported to `tmp/codex-sol/runner-commit/index-tree/` on top of the committed environment port `3713863`. Release build `3c06a3ca8e714ca4abe25db1d0b314a0` passed with ten warnings and zero errors through the shared heavy-run wrapper. The three exported source files matched the scoped candidate before and after the build and CLI runs.

The two-line mismatch run `b8585dc6a44c416bbf1f29442c317e5b` used `tmp/opus/uf/abort2.calc` and exited 1. Stdout was:

```text
In [1]: 1 m + 1 kg
Error on line 1: Units don't match Identifier (Symbol "meters"), Identifier (Symbol "g")
In [2]: 2 + 2
Out[2]: 4
```

The existing error smoke file ran as `e8773b85e46746dd97cbee10a6185bda` and exited 1. The transcript retained the blank physical line. The parse error appeared on line 4, the unknown function on line 5 and the circular assignment on line 6. Line 7 returned 6, confirming continuation and preservation of the previous assignment. Function definition and invocation printed `defined f/1` and 3. The compound conversion printed `1 minute, 30 second` without debug output.

The existing success smoke file ran as `8f7fe6fe3fd847f6842c9ecde00bf9ba` and exited 0. The transcript preserved physical line numbers and printed the expected assignment, function and compound-conversion results. The first result after the two blank lines appeared at line 5.

Every run printed the exchange-rate progress message only to stderr. Stdout contained the transcript without a welcome banner, download message or compound-unit debug output. The separated captures are `tmp/codex-sol/runner-commit/{abort2,smoke,success}.{stdout,stderr}.txt`. `run-manifest.json` records the commands' input paths and run ids; `run-results.json` records the exit statuses and captured streams.
