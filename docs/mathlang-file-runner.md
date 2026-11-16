# Mathlang text-file runner

## Behaviour

`commandline-calc --file <path>` runs one mathlang statement per physical line. The file option selects calculator mode without the startup banner or mode prompt. The file and interactive calculator share one environment. Definitions, variables and custom units therefore remain available after the file finishes. Whitespace-only lines produce no output. Transcript numbers retain the physical line numbers, including skipped blank lines.

The calculator continues interactively after the file when both console input and output are interactive. A short message explains the continuation and the `q` command to quit. A run with either stream redirected prints only the file transcript and exits without starting the interactive calculator.

Each statement prints its source with the existing `In [n]:` format. A successful evaluation prints the existing formatted value with `Out[n]:`. An assignment prints its evaluated value. Function definitions retain their existing confirmation text.

For example, a file containing `a <- 2` and then `a + 3` prints:

```text
In [1]: a <- 2
Out[1]: 2
In [2]: a + 3
Out[2]: 5
```

The runner reports the physical line number for a parse failure, an `EvaluationError` or a `Failure` raised while formatting the result. The runner continues with the next statement. A run with interactive input and output continues in the calculator even after a line failure or file-reading failure. The process retains the file exit status after the interactive calculator quits. Any reported line failure or file-reading failure produces a nonzero exit status. A successful file, including an empty file, produces zero. The existing interactive calculator and dice modes keep their command forms and result display.

The stdout stream contains the transcript and any interactive continuation message, prompts and results. Exchange-rate download progress and failures use stderr. Compound-unit formatting prints only the formatted result.

## Implementation

The runner reuses `parse`, `eval` and `ExpressionChoice.PrettyPrint`. A `Failure` raised by `PrettyPrint` becomes a line error at the per-line boundary. The parser is called after each preceding statement has been evaluated, so custom units introduced earlier remain available. `System.IO.File.ReadLines` and an FSharp.Core sequence fold provide sequential traversal without retaining the transcript. Driver time is linear in the source length, excluding parsing and mathematical evaluation. Driver memory is bounded by one line, excluding the environment and mathematical results. The control-flow catalogue was considered; an execution framework adds no useful behaviour to this sequential operation.

`ExpressionChoice.String` carries successful text, including English-number output and function-definition confirmations. `EvaluationError of string` carries start-of-line refusals, arity mismatch, unknown-function errors, circular-assignment refusals and failures caught by `evalLive`. The formatter prints the message for either case. The runner uses `EvaluationError` to count failed lines without recognizing message text. The standalone `calc.fsx` script keeps its separate evaluator; the file runner uses the compiled parser and evaluator.

## Verification

The CLI smoke file covers an assignment and a later use, a blank line, a parse error, an unknown function, a circular assignment and a function-definition confirmation. Runs with and without errors check the corresponding exit status. A compound-unit line checks that the stdout transcript contains no debug output. A file containing `1 m + 1 kg` and `2 + 2` checks the units error on line 1, `Out[2]: 4` and exit 1. The build uses `../CorpusCallosum/scripts/heavy-run.ps1` by path.
