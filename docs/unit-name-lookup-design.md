# Unit names in an open registry

A number followed by an unknown word introduces a custom unit. The calculator therefore has an open unit vocabulary. A spelling change must be tested against the units already registered before that spelling can identify a unit.

The parser previously shortened every name with `depluralize`. The evaluator shortened custom names again. `2 glasses + 1 glass` consequently compared dimensions named `glasse` and `gla` and failed. Unit-name lookup now keeps registered keys intact and uses inflection only to search for an existing key.

## Resolution

The complete-name parser and the numeric custom-unit fallback share one resolver. The resolver takes the input name and the existing `ParseState.CustomUnits` set.

1. The resolver looks for the exact built-in alias, then the exact custom key. Both exact lookups happen before inflection. A built-in alias takes precedence when both registries contain the identical spelling.
2. An unknown name produces at most two candidates: Humanizer's singular form, then its plural form. Both calls pass `false` for the flag that would assert the input's plurality. Duplicate candidates and the unchanged input are removed. A candidate identifies a unit only when the candidate matches an existing built-in alias or custom key. The first matching candidate wins; an exact registered spelling selects a specific unit when two inferred forms name different units.
3. A one-letter built-in is accepted only by exact lookup. An unknown `ms` cannot infer the built-in `m`. Multi-letter symbols remain eligible candidates: `kWs`, `kms` and `lbs` can reach the registered `kW`, `km` and `lb`. This rule adds no missing aliases.
4. A numeric introduction that matches nothing registers its complete spelling. `2 glasses` registers `glasses`; a later `glass` finds that key through the plural candidate. Reversing the introduction order instead keeps `glass`. An unknown `5 metrs` registers `metrs`.
5. `defunit:` registers the exact input spelling. Explicit declarations of `glass` and `glasses` therefore establish two distinct dimensions, and exact lookup preserves that distinction. The existing numeric introduction and declaration paths are the only paths that create keys. A bare unknown word and an unknown conversion target retain their existing variable or failure behavior.

Custom keys remain case-sensitive. Existing token parsers retain their casing and prefix rules. The change does not add global lowercasing or new unit vocabulary.

## Parser and evaluator

The existing unit declarations supply literal aliases and their prefixed forms to `allUnits`. No lookup key is derived by removing a suffix. The token-parser declaration order stays intact because a shorter case-insensitive alternative can consume the prefix of a longer alias.

The complete-name parser resolves both built-in and custom units, so the separate `customUnitParser` alternative is unnecessary. Unit atoms, powers, symbolic quantities, standalone units and conversion targets carry the selected `UnitExpr`. The numeric fallback uses the same resolver before registering an unknown name.

The evaluator constructs a custom unit with `Units.Units(key, key)`. The evaluator never inflects the key. The existing `customUnitsIn` traversal and `Env.AddCustomUnits` carry the selected keys across statements. The lookup itself adds no AST case, environment field or mutable registry.

The alias list retains its declaration order. Display labels remain the formatter's responsibility. The lookup change removes derived aliases such as `inche`; the declared `inches` alias remains available. The implementation review records the calculator comparisons and the separate existing custom-unit printing boundary.

## Removing and listing custom units

Three statements manage the registry. `undef unit widgets` removes one custom unit, `undef units` removes every custom unit, and `list units` prints them. Each statement is recognised only alone on a line, as `open x` is. `undef` and `list` are reserved words, as `open` and `trace` already are, so neither can name a unit or a variable.

| Statement | Reply when units exist | Reply otherwise |
| --- | --- | --- |
| `undef unit widgets` | `removed widgets` | `widgets is not a custom unit` |
| `undef units` | `removed 2 custom units` | `no custom units to remove` |
| `list units` | `gizmos, widgets` | `no custom units` |

The listing is sorted, so its text does not depend on set order. The name after `undef unit` is the registered key as typed. `2 widgets` registers `widgets`, so `undef unit widgets` removes it and `undef unit widget` reports that `widget` is not a custom unit. No inflection search runs, because the name comes from `list units`.

`Env.RemoveCustomUnit` returns whether the key was registered, and `Env.ClearCustomUnits` returns the number of keys removed. Each changes the set in one transaction, so `Env.IsCustomUnit` and the parse seed see the change, and an adaptive result that read `IsCustomUnit` earlier re-runs once.

Removal changes name lookup and leaves stored expressions alone. After `a <- 2 widgets` and `undef unit widgets`, `a` still prints `2 widgets` because the stored expression keeps its parsed unit. Text parsed afterwards sees the change: a bare `widgets` is an ordinary variable, and `3 widgets` registers the unit again.

## Library and cost

`Humanizer.Core` 3.0.10 supplies English regular and irregular inflection, including `person` and `people`. Its candidates remain guesses until a registry lookup succeeds. The calculator does not change Humanizer's process-wide vocabulary. The parser project targets .NET 8, and the package's net8.0 asset has no package dependencies. See the [package](https://www.nuget.org/packages/Humanizer.Core/3.0.10) and [inflection API](https://humanizr.net/docs/api/Humanizer.InflectorExtensions/).

A lookup performs a bounded number of built-in dictionary lookups and at most three custom-set lookups, including the exact spelling. Dictionary lookup is expected O(1); each custom-set lookup is O(log U) for U registered keys. Inflection depends on the name length and Humanizer's pinned rule set rather than U. Candidate storage is O(L) for name length L. The existing set grows only on an actual custom-unit introduction. Built-in initialization remains proportional to the fixed alias count times the existing prefix count. No registry scan, alias cache or parallel registry is needed.

## Verification contract

The accepted test gate consists of one 200-case property and two boundary examples. The property uses fixed regular and irregular pairs independent of Humanizer. Generated rational coefficients are added through the parser and evaluator in both introduction orders. The independent model expects the coefficient sum in the first spelling's dimension. The examples preserve distinct explicit declarations and block inferring a one-letter built-in from an unknown name.

The existing scale-word property expects a longer unknown word to retain its typed spelling. Calculator comparisons cover ordinary unit output, custom names and powers, conversion targets, and the existing display boundary. Focused tests and isolated Release builds run through `scripts/heavy-run.ps1`. The review record names completed checks and their limits.
