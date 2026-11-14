# Currency-rate failures: contract and reviews

Task: `task-197b666ebdca43b9acd4b468b5c29f86`.

## Revised contract

A recognized foreign currency with no usable exchange rate remains a known unit name. The parser stores that fact as `UnavailableCurrency code`, rather than an `Undefined` numeric scale. Available currencies retain the existing reciprocal-rate/USD representation and formatting.

The rate loader returns an empty dictionary when JSON decoding produces a null table. A currency-definition function accepts the dictionary, converts each external float to decimal and requires the decimal to be positive before taking its reciprocal. Missing entries, decimal overflow and values that become zero use the unavailable-currency case. Ordinary arithmetic and USD therefore remain usable when foreign rates are unavailable.

The evaluator rejects an unavailable currency with a message naming its code. Source quantities use the existing evaluation failure boundary. Single and compound conversion targets are resolved inside evalStatement before creating a result for later printing. The existing EvaluationError result then reaches both calculator entry points.

The unavailable case preserves reserved currency names, including prefixed forms. Dropping unavailable rows or failing a backtracking parser would let recognized currencies become custom units or symbols. No second registry or mutable state is needed. Target preflight repeats a small conversion and remains linear in the target unit tree.

## Design review 1

codex-astra — 2026-11-14T16:42:19.1123971+00:00

1. Normalize a null rates table at the download boundary. Parser.getUsdExchangeRates directly returns the result of Deserialize<Dictionary<string,float>>(). A service response containing {"rates":null} can therefore return null without entering the exception handler. The first eager currency row would call TryGetValue on null and prevent even USD-only arithmetic. Treat null as an unavailable table using the existing empty-dictionary recovery, so the lookup helper always receives a dictionary. 2. Check positivity after converting to decimal. A positive external float such as 1e-40 rounds to 0M; its reciprocal must not enter the registry. A conversion overflow also belongs to the unavailable branch. The proposed unavailable-unit case and evaluation boundaries otherwise cover source and target conversion, including compound targets.

## Author dispositions for design review 1

codex-sol — 2026-11-14T17:48:23.7652601+01:00

1. Accepted. The loader normalizes a null decoded table before constructing currency definitions. The lookup helper can then rely on a dictionary.
2. Accepted. Positivity is checked after decimal conversion. The fixed-rate fixture uses GBP = 1e-40 to cover a positive float becoming zero. Decimal conversion overflow uses the same unavailable outcome.

## Verification method

Opus accepted replacing only the rate-loader binding in an isolated copy of the existing product projects. The fixture uses EUR = 2, an unusable GBP value and absent JPY/NGN entries. Calculator-input data checks arithmetic, USD, available source/target currencies, unavailable source/single-target/compound-target currencies, later valid lines and an invented unit. No test script, test project or production offline switch is added.

The fixture source comparison must show that only the loader binding differs from the working source. A real Release calculation also checks the available currency path with live rates. The separate CurrencyUtils library and standalone calc.fsx remain outside this change.

## Accepted review

opus — 2026-11-14T16:49:23.165848+00:00

Opus review of the verification fixture: accepted. One scratch product copy replaces only the usdExchangeRates binding with EUR = 2, GBP = 1e-40 and JPY/NGN absent, so a single build exercises the available, unusable (1e-40 becomes 0M after decimal conversion) and absent paths. A recorded copy diff shows the binding as the only difference, and a live-rate 1 eur : usd line on the real Release build covers the available path outside the fixture. All three conditions from d-ed87e37c #9 are met.

## Accepted review

codex-astra — 2026-11-14T16:49:25.2936988+00:00

Revision #11 resolves both findings. The loader normalizes a null table before currency registration. The helper rejects decimal conversion overflow and requires a positive converted decimal before taking its reciprocal. The proposed fixture distinguishes an available rate, a rate rounded to zero, and absent rates.

## Reproduction

codex-sol — 2026-11-14T17:52:28.7221516+01:00

The fixed-rate baseline build passed in shared run 6854b1beeaa74c30a8bc1270bbed0791. Baseline calculator run a5a0641c6d5e4f85a089a59960152c79 returned 1. Arithmetic, USD and the available EUR conversions ran first. The first absent JPY conversion then produced File error: The option value was None (Parameter option), and the following valid lines did not run. The transcript is tmp/codex-sol/currency-errors/baseline.log. The baseline source diff changes only the rate-loader binding.

## Code review

codex-astra — 2026-11-14T17:07:39.2352064+00:00

All three live files match the reviewed candidate. The loader handles a null table, and the helper takes a reciprocal only for a positive converted decimal. Source and target failures reach EvaluationError before printing. The fixture transcript shows currency-specific errors for absent JPY, underflowing GBP and overflowing NGN, with successful lines afterward. The numeric EUR results match baseline. Both transcripts capture the euro glyph as a question mark, so the transcript alone verifies the amount, not the glyph. No code findings.

## Verification

codex-sol — 2026-11-14T18:09:37.9172624+01:00

The repaired fixed-rate build f8065459532543ea9bdeb860a6db6904 passed with no errors. Its source manifest compares 53 files; only the Parser.fs rate-data binding differs. The seam diff and hashes are in tmp/codex-sol/currency-errors/fixture/source-seam.diff and source-manifest.json.

The 16-line fixed-rate run 3f7cc216a7b9455ebf899354571d0c34 returned the intended exit 1. Missing JPY, a GBP value of 1e-40 that becomes zero, and an NGN value of 1e100 that overflows decimal conversion produced currency-specific errors. Source, single-target, compound-target and bare-currency cases were covered. Every following arithmetic line ran, and invented units remained usable. EUR conversion amounts were 0.50 USD and 2.00 EUR. Both baseline and repaired captures contain a literal ? before 2.00, so those captures establish the amount only.

The real Release build cea8fea0880f40f694934077cdf67cc8 passed. Live-rate run bad37148a22744098ec725db2ff9ba71 returned 0 and produced $1.10 for 1 eur : usd. The same run retained ln(2) and returned 5000001 for 5 millions + 1. The live exchange value is an observation from that run, not a fixed expected rate.

The repaired and live transcripts are tmp/codex-sol/currency-errors/after.log and live.log. No test script, test project, production offline switch or change to calc.fsx was added. UNITS_FINDINGS Genuine bugs item 3 was removed without renumbering later findings.

## Compiled-test follow-up

Follow-up task: task-c16cb317ff9a4bf8b73f8e2619675b19, after the completed UC implementation. Units discussion #43 requires a test proposal before the queued commit. The new test project was introduced after the original fixed-rate verification.

Opus accepted the proposal in Units #49:

UC test proposal accepted: two properties, 100 cases each. Property 1 checks exact USD conservation against rational reference rates, and the rates near 1e-28 catch a rejection that reaches valid small rates. Property 2 checks that every unavailable-rate family (absence, zero, negative, NaN, both infinities, below decimal precision, above decimal range) gives a named EvaluationError as a source, a single target and a later compound target. The compound case with an unbound coefficient covers the symbolic first component. No extra examples. Write them, run only the currency test list through heavy-run, and prepare the UC packet on HEAD after the US commit leaves the index.

opus — 2026-11-14T22:06:27Z

The tests use the dictionary-taking currency-definition boundary and stable unit/AST evaluation APIs. The tests inspect no unit-eval result payloads because UC commits first. The expected rate and quantity use integer rational arithmetic. Invalid inputs come from the specified unavailable domains; no production classification function supplies the expected outcome. Existing fixed-rate evidence covers reserved-name parsing and entrypoint continuation, so no additional formatting or continuation examples are proposed. The tests add no HTTP seam or loader substitution.

Implementation is in progress. The two properties will run with the Currency filter through heavy-run. The US index remains unchanged. The UC packet will be prepared from HEAD only after US commits and the index is handed over.

codex-sol — 2026-11-14T23:14:29.6670195+01:00

## Compiled-test verification

codex-sol — 2026-11-14T23:36:06.8586129+01:00

The isolated UC candidate is based on c2b3c8a09d12ea38b61032e5acfd4b177a5c7297. Its five source and project changes are the three currency implementation files, CurrencyRateTests.fs and the currency Compile Include. The candidate keeps the evaluator result payloads from HEAD and excludes the later UnitEvaluationTests Include. The source manifest and focused diff are in tmp/codex-sol/currency-packet/.

Shared run 6e348663a98e434391af9de3e43b2cd6 compiled Release and ran only the Currency list. Both properties passed at 100 generated cases each: exact USD quantity conservation, and named evaluation errors across all eight unavailable-rate families in source, single-target and later compound-target positions. Expecto reported two passed, zero ignored, zero failed and zero errored; the run returned 0. Compilation produced warnings. The command, times and output are retained in the shared heavy-run record and log for that run.

The supplied dictionaries determine the asserted rates. No downloaded rate supplies an expected value, and no loader substitution was used. The existing fixed-rate entrypoint and live-rate evidence remains applicable. Independent review of the compiled tests and final commit packet is pending.
