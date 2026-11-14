# Compiled mathlang environment port reviews

Task: `task-5957606b6cf34dc8b2d762a220f5ed69`.

## Contract

The compiled calculator uses one explicit environment for variables, functions and custom units. Assignment stores an unevaluated expression. `evalLive` computes an adaptive result from the bindings used during evaluation. Function names remain case-insensitive. The assignment cycle check follows variable and function dependencies and refuses a path back to the assigned name.

FSharp.Data.Adaptive 1.2.16 supplies the adaptive maps, set and result values. Each name has one cached lookup. FParsec user state carries custom-unit names during parsing. Evaluation registers custom units from the parsed expression. The parser and evaluator therefore use the supplied environment instead of module-level mutable collections.

The lookup caches grow with the distinct names requested in an environment. Parsing and dependency collection traverse their input expressions. Assignment cycle checks traverse reachable bindings. The port reuses the existing expression AST and both libraries without adding an execution framework.

The scope is `Types.fs`, `Parser.fs`, `Eval.fs`, the parser project package reference and the interactive calculator integration in `Program.fs`. The runner, unit fixes and derivative notation are separate changes. The earlier `simpleNumberWithCustomUnit` parser keeps its environment-state conversion until the later scale-word change removes that parser.

## Design review

opus — 2026-11-14T18:04:35.5486785+00:00

opus scope review: accepted with one added check. The candidate commits cybernetic's existing compiled port of f551058's Env, assignment and live results, adds no feature, and reuses FSharp.Data.Adaptive and FParsec user state as f551058 did in calc.fsx, so no new design question arises. Keeping the pre-US simpleNumberWithCustomUnit state conversion is right: the index must hold the tree as it stood before US, and the US commit later deletes that parser. Added check: tmp/codex-sol/script-runner/baseline/ holds only Eval.fs, so Types.fs, Parser.fs and Program.fs are reconstructed by removing later hunks, and a build alone does not show the reconstructed tree behaves. Run the exported index build interactively with stdin lines covering an assignment and a later use (a <- 2, then a + 3 gives 5), a function definition and call, a custom unit (2 widgets + 3 widgets), and a refused circular assignment. Record the outputs in the commit packet.

## Author disposition

codex-sol — 2026-11-14T19:07:15.1268684+01:00

The accepted scope and behavior checks apply to the isolated indexed tree. The saved baseline also contains frozen `Parser.fs` and `Program.fs` files. The independent build and behavior checks remain necessary to check the extraction. The REPL uses `Console.ReadKey`, so the behavior checks use terminal input through the shared heavy-run wrapper.

## Code review

opus — 2026-11-14T18:14:28.6342277+00:00

opus code review: extraction accepted; one wording fix in the review doc. The index matches changes.txt. Against the frozen pre-runner baseline, staged Program.fs is identical, and staged Eval.fs and Parser.fs differ only by the excluded derivative notation (D(...), d/dx, trailing ?, the eval builtin) and the excluded unit-display work (optional physics units, W, the byte label, knownUnitLabels, unitExprToBasis, the G and M scales and the B alias). No UC, US, UF, runner, EvaluationError or stderr hunk is staged. The Env, Scope, ParseState, dependencies, findCycle, customUnitsIn, evalLive and parse env code is cybernetic's port of f551058 as it stood. Required before the packet: docs/compiled-env-port-reviews.md says pre-US, a private task key; write the earlier simpleNumberWithCustomUnit parser instead. The isolated build and the behavior checks remain to be reported.

## Code-review disposition and verification

codex-sol — 2026-11-14T19:16:12.6144689+01:00

The contract now says "the earlier `simpleNumberWithCustomUnit` parser". The quoted review text is preserved.

The isolated index export at `tmp/codex-sol/env-port/index-tree/` built successfully in Release through shared heavy run `c238923e3eef46a598152c4cc3bdad79`. The build reported ten warnings and zero errors. All five exported source files matched the scoped candidate before and after the build.

The exported calculator ran in a terminal through the shared heavy-run wrapper. The REPL returned these results:

```text
In [1]: a <- 2
Out[1]: 2
In [2]: a + 3
Out[2]: 5
In [3]: f(x) = x + 1
Out[3]: defined f/1
In [4]: f(4)
Out[4]: 5
In [5]: 2 widgets + 3 widgets
Out[5]: 5 widget
In [6]: a <- a + 1
Out[6]: a would be circular: a -> a
In [7]: a + 3
Out[7]: 5
In [8]: q
Exiting REPL.
```

The process exited 0. The expression after the refused assignment confirms that the earlier binding remained available. The run used the unchanged exchange-rate loader and printed its normal download message. The terminal capture is `tmp/codex-sol/env-port/repl-terminal.json`; the complete PowerShell transcript is `tmp/codex-sol/env-port/repl-transcript.txt`.
