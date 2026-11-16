# Calculator notation and symbolic workflow updates

The calculator now retains the requested notation in unit conversions and supports explicit evaluation of derivative expressions. Money formatting and error messages use readable calculator notation. The learning material linked by the repository indexes is included with its source files.

## Unit conversions and money

Calculator conversions use the library's structured unit display basis. The basis carries the magnitude of one requested unit, its dimension and its notation. The coefficient counts that requested unit, so the formatter prints one count with the requested notation. Integer coefficients remain integers, while fractional coefficients use decimal significant-digit formatting. Compound units retain their product, quotient and power structure. Single-letter unit names are case sensitive.

`Units.To` now returns `string option` instead of `(string * int) option`. The removed integer was a written-length estimate. Structural scoring already controls automatic unit selection, so the estimate no longer has a caller. Source callers must stop extracting the old tuple. The display smoke examples use the new result.

Money in a compound unit's numerator now uses the existing million-and-larger word scale. A rate retains the count in its selected unit rather than converting the amount a second time. Direct money amounts below a million now print two decimal places from the unrounded value. Sign placement, symbolic amounts and large-amount words retain their existing rules.

Incompatible-unit errors now use the retained display notation for the source and parsed target. The error identifies the units being combined or converted, while the arithmetic still uses their original scale and dimension. A dimensionless operand reads as "a plain number" instead of a misleading value of 1.

## Symbolic expressions

The compiled calculator now accepts `D(expression, variable)` and Leibniz notation such as `d/dx (x^2)`. Derivatives remain symbolic until `eval(...)` or a trailing `?` requests evaluation. The evaluator hides an assignment to the differentiation variable while evaluating the derivative body, so assigning a number to that name does not replace the symbolic differentiation variable.

Core expression traversals now descend into tuple elements during symbol replacement, variable lookup and simplification. Logical, comparison and piecewise expressions simplify through the existing operator constructors. Four-argument sum and product handling is limited to those operators. Other four-argument nodes, such as definite integrals, now follow the general argument-simplification path instead of retaining their arguments unchanged.

## Project material and versioning

The README now links the project guide and the traced prime proof. The mathematical-notes index links the Control tutorial, explainer, coverage audit and outline, with the rendered HTML retained alongside the source. The Reckoner example uses distinct demo variable names.

The library version is now `0.9.14`. The version script increments the patch component without rolling the minor component after patch 9. The test project now lists unit-evaluation code before currency-rate tests.

## Verification

The assembled Release calculator build passed with eight warnings and no errors. The full compiled test suite passed all 55 behaviours; the generated properties completed 100 or 200 cases each, as listed in the review record. A CLI transcript checked cents, large money-rate words, typed-unit errors and the plain-number error. Derivative evaluation produced the same symbolic result before and after assigning a number to the bound variable. A byte-to-bit conversion retained its scale and information label. The deliberate error lines produced exit status 1 while later statements still ran.

Focused unit-merge checks previously covered the structured display integration. Separate scratch-tree checks included thirty value displays unchanged by the typed-unit error revision. The learning scripts require their existing local packages and supporting libraries; the calculator build does not execute those documents.