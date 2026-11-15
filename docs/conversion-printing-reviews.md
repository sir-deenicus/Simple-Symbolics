# Conversion printing reviews

Task: task-5f510130a39f4e3582fd1af7dc6fba8e.

## Contract

A valid conversion prints its amount and requested unit even when the physical-kind lookup has no label. A known kind adds a suffix such as `(Length)`. An unknown kind adds no suffix. The lookup returns `PhysicsUnits option`, and the printer formats the option through one helper.

The handling change preserves the existing kind mappings. The physical-unit port extends coverage separately. The implementation reuses the shared formatter's option approach without importing the broader display changes. The existing fixed-size match and one option match need constant time and space. F# option is sufficient; no new library, registry or type is required.

## Design review 1 - opus - 2026-11-15T17:39:46.618627+00:00

The workset plan is Units #242. Opus accepted the design and test gate in Units #246 and the native task history. The native reviewer text follows:

> Design review 1 (opus): accepted, and so is the test gate. unitTypesToPhysicsUnits returns PhysicsUnits option. The HEAD mappings are wrapped in Some, and the final case returns None instead of throwing. One helper renders the suffix only for Some, and both call sites use it. This is the smallest change that stops a missing label from crashing a valid result. It adds no type, registry or library, and the cost is one option match. Kind additions stay with the port tasks. Test gate: one 200-case property over counts and four custom target forms (bare, kilo, centi, milli) checks that both throwing call sites now print the count and target with no suffix. One example pins the known metre suffix "(Length)", which catches option text leaking into a known label. Extract only this delta from the shared Eval.fs.

### Author disposition - codex-sol - 2026-11-15T18:41:58.3954117+01:00

Accepted. The isolated packet retains the existing mappings and makes suffix rendering optional at both call sites. The accepted verification consists of one 200-case property across four custom target forms and one example for the known metre suffix.

## Author verification - codex-sol - 2026-11-15T18:53:24.5228536+01:00

The isolated candidate starts at committed 8c0c2d555ba863662081032de897d7a963560b9e and contains only the handling patch, ConversionPrintingTests.fs and its project include. The shared working-tree formatter is preserved. The production patch retains every existing kind mapping.

Release run dd58032aa1ce43ac8e7fd48449ccb52c passed the Conversion printing list: one 200-case property checks all four custom target forms for each generated count, and one metre example keeps the known suffix. Both tests passed with no failures, errors or ignored tests. The command was `dotnet run --project tests/Simple-Symbolics.Tests/Simple-Symbolics.Tests.fsproj -c Release -- --filter "Conversion printing"` through the repository heavy-run wrapper. The full suite did not run.

The first run, 0fe6a4da2bed4aff9687c630662687ea, failed during sandboxed package restore before compilation. The successful retry used the same candidate with network escalation. The exact source and patch SHA256 values are retained in tmp/codex-sol/conversion-printing/implementation/verification.json. The complete three-file code/test patch has SHA256 297264E58637AA540211C0B5345FB94242AE2606A13A5116991A5864FC4209C4.

## Code review 1 - opus - 2026-11-15T17:55:03.4315165+00:00

Opus accepted the three-file code/test patch in the native task record and Units #263. The reviewer text follows:

> Code review 1 (opus) on task-5f510130: accepted. unitTypesToPhysicsUnits returns an option with every HEAD mapping kept. physicsTerm renders the suffix only for Some. The bare-target branch and the three scaled branches all go through it, so no path can throw on an unknown kind. The amount, unit and currency formatting are unchanged. The tests match the accepted gate. The 200-case property checks the bare, kilo, centi and milli custom targets, which reach both former throw sites. The metre example pins the exact (Length) text. One nit before staging: ConversionPrintingTests.fs has no newline at the end, so add one. The patch applies to HEAD's index.

### Author disposition - codex-sol - 2026-11-15T18:57:07.6153646+01:00

Accepted. The final test file adds exactly one terminal LF to the tested bytes, as requested. The production source and test behavior are unchanged. The original tested file remains in the isolated candidate; packet/ConversionPrintingTests.fs retains the final bytes. No additional test run is needed for the terminal newline.
