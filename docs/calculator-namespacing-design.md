# Variables and units in the calculator

An identifier in an expression denotes a variable. A unit follows an amount or occurs in a conversion target. The same spelling can have both meanings on one line. After `m <- 3`, the first `m` in `m m : cm` supplies the amount and the second supplies the metre. The result is 300 centimetres. One metre is written `1 m`.

## Meaning of a name

| Input | Meaning |
| --- | --- |
| `m`, `m^2`, `[m]`, `f(m)` | Each occurrence of `m` reads the variable. An unbound `m` remains a symbol in symbolic arithmetic. |
| `f(m) = m + 1` | The body reads the parameter, even if an outer variable or unit has the same name. |
| `m(s)` | The existing call rules select the target. The argument reads the variable `s`. |
| `m*s`, `kg*m/s^2` | Arithmetic on variables. The corresponding unit quantities are `1 m*s` and `1 kg*m/s^2`. |
| `3 m`, `3m`, `a m`, `(a+b) m` | The suffix is a unit. A variable amount needs a space before the suffix. A parenthesized amount keeps its optional space. |
| `1 m : ft`, `a m : ft in` | The target names denote units, including when variables named `ft` and `in` exist. |
| `x <- 5` then `2*x` | The product is 10. |
| `x <- 5` then `2x` or `2 x` | The amount is 2 in unit x. The first numeric use introduces x if unit lookup fails. The variable still reads as 5. |

The rule applies to ordinary identifiers. Reserved words, temporal literals, scale words, output modifiers and the existing special forms keep their grammars. A name in a binding position still binds a variable or parameter. A callable position still uses the applicable function lookup rules. In particular a function called `g` can appear as a named callback in `map(g, xs)` when that operation is available. A plain `g` in arithmetic does not call the function.

## Where a unit ends

An amount can carry a compound unit. Within a suffix, `*` or `/` continues the unit if a unit term follows. Spaces around the operator make no difference. A unit term can include parentheses and an integer power. In `3 kg / m` the denominator is metres even after `m <- 3`. In `(3 kg) / m` the closing parenthesis ends the quantity, so division uses the variable. Group the **quantity** to force arithmetic. Grouping the denominator alone permits a grouped unit. In `3 kg / 2` the divisor is a number and the division is arithmetic.

This preserves the calculator's compact compound notation and its spacing guarantee. There is a cost. For an unknown unit x, `3 kg / x` divides by the variable. After `defunit:x`, a fresh parse reads kilograms per x. A saved expression keeps its original parse. The stable spelling for division by the variable is `(3 kg) / x`. A stricter grammar could require parentheses around every compound suffix, such as `3 (kg/m)`, and reserve outer operators for arithmetic. That would silently change the meaning of existing `3 kg/m` and `3 m/s` inputs. The proposed design preserves those inputs.

## Decisions about existing behaviour

**Standalone units.** A bare name currently becomes an implicit quantity before variable lookup. A preference for bound variables would still give `m` two meanings as a binding came and went. It would also require knowledge of local parameters and forward references during parsing or a delayed choice during evaluation. A fixed expression meaning works for stored expressions, functions, symbolic operands and live results. The price is a source change. Writers who intended units must change `m / 2` to `1 m / 2` and `kg + 1 kg` to `1 kg + 1 kg`. A converter that blindly inserts ones would corrupt genuine variables. Existing examples, tests and saved scripts need a review by intent.

**Variables.** Reassignment and function redefinition remain live. A stored `y <- x + 1` depends on x even when x is initially unbound. Declaring, introducing or removing a unit called x does not change that dependency. After `open x`, an ordinary read returns to the unbound variable rules. Operations that require a bound value or an unassigned symbol retain their own checks.

**Numeric adjacency.** Both `2x` and `2 x` already allow an open vocabulary. Using a binding to choose multiplication would make an unrelated assignment change the meaning of a later quantity. Splitting the forms by whitespace would change common compact inputs such as `3m`. An explicit product works for every variable. The existing lowercase `pi` exception keeps `2pi` and `2 pi` as products with the current pi binding, including the existing exponent rule. An explicit `defunit:pi` selects a unit in those numeric forms. Bare `pi` still reads its binding and `2*pi` always multiplies. Longer words such as `pizzas` keep the ordinary unit rule.

**Unit lookup.** Only numeric introduction and `defunit:` create custom keys. Variable and parenthesized amounts require an existing suffix. An unknown conversion target fails. Bare identifiers never create or consult unit keys. Explicit declarations still store the exact spelling. A declared built-in retains its unit meaning even if the same custom key is stored. At each eligible probe, a declared built-in precedes a custom key, then a generated name. The literal probe precedes singular and plural probes. The restrictions on one-letter aliases and joined symbols in the unit-name inflection design still apply. For example, after `defunit:ks`, `1 k` can denote the custom unit while `k` reads the variable. No new alias, inflection rule or change to first-use custom powers is needed.

**Removal.** The custom-unit operations `undef unit x`, `undef units` and `list units` act on the registry. A stored quantity keeps its parsed unit after removal. A fresh numeric use can reintroduce the key. A new conversion target cannot. The separate variable operation `open x` leaves the registry intact.

## Implementation boundary and cost

The existing FParsec grammar and the separate maps and set in `Types.fs` already represent the distinction. No new library, name table, syntax tree case or pass is needed.

1. In `Parser.fs`, remove the `standaloneUnitAsOne` alternative from `atomChoices` and the unused parser. Keep the number, variable and parenthesis suffix parsers, call parsing, and output grammar. The base in `m m` now reaches `variableWithUnit`. Keep live variables out of `ParseState`.
2. In `Eval.fs`, the `Variable(Identifier(Symbol s))` case evaluates a binding or returns `UnitsExpr.Var s`. Remove both fallbacks to units. Returning the existing variable representation preserves symbolic conversion and solver handling. Remove the unused private `Scope.IsCustomUnit` field and initializer. Keep `Env.IsCustomUnit` for adaptive registry readers, and keep the unit tables for literal quantities, conversions and dates.
3. Keep dependency analysis on the parsed tree. No expression rewrite is needed when the registry changes. Check callers that construct a variable to mean one unit and writers that emit a bare unit as executable input. Use a quantity in those contexts. Display labels and targets after a colon still omit the coefficient.

An ordinary bare read loses a speculative unit parse and the unbound path loses the registry probes and adaptive membership dependency. The variable lookup cost is unchanged. Unit positions retain their existing lookups, including at most three custom set searches at O(log U) each for U keys in the name resolver. No extra persistent storage or scan over bindings is required.

## Verification at the Mathlang merge point

- Replace the existing fresh-session letter loop in `UnitNameTests.fs`. All 52 bare ASCII letters must give their own symbols. Preserve the inflection regression in unit position by checking the 13 literal aliases against their expected units and the remaining letters against their own custom dimensions after numeric introduction in fresh sessions. A quantity check alone misses a false match such as `1 c` becoming centiseconds.
- Exercise one live result across assignment, reassignment and removal of a same-named unit. Start with unbound x in `y <- x + 1`. After `defunit:x` both the saved reader and a fresh read of x must still be symbolic. Bind x to 5. The reader now gives 6. Remove unit x and reintroduce it with `2x`. Check that `2 x` has the same unit and `2*x` gives 10. Reassign x to 7 and check that the reader gives 8. The registry operation tests already cover retention of a saved quantity.
- With `m <- 4` and `f(m) = m m`, the conversion `f(3) : cm` must give 300 centimetres. The different outer m exposes accidental capture. Check the difference between `3 kg / m` and `(3 kg) / m` with m bound to 3.
- Migrate the two implicit-one examples in `CalculatorBehaviourTests.fs` and any other inputs that intend units. Retain the 200-case spacing property, the 200-case power conversion property, the 200-case custom inflection property and the pi boundaries. Update the calculator grammar, migration examples, unit inflection wording and any callback guidance that assumes unit capture in ordinary arguments.
