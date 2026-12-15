# Calculator algebra on function values

Commit subject: feat(mathlang): differentiate and compose calculator functions

A calculator user can now differentiate a function and apply the result. With `square(t) = t^2 + 1`, `slope <- D(t, square)` binds a function. Then `slope(3)` gives 6. The same operations work on assigned lambdas.

Calculator functions already kept their written bodies for ordinary calls. For example, `e -> expand(e)` expands the expression supplied by the preceding step. Before this change, `D(t, square)` produced a held expression with the name square in it. Applying that result as a function failed.

D, simplify and compose can now turn a unary calculator function into a symbolic formula. The evaluator applies the function to a fresh symbol once and stores the parameter and body. Application and composition use the symbolic library's function expression. The formula keeps the user's parameter name through substitution. D uses the formula's parameter when the written name matches. Otherwise it differentiates with respect to a free symbol. Simplify and `?` transform the formula body and leave the result callable. D applied to an ordinary expression still gives a held derivative.

A bare function operand checks for a variable binding first, then a named function. The assignment cycle check follows the same function dependencies.

A formula that uses its parameter takes a dimensionless argument. A dimensionless quantity supplies its scalar amount. A constant formula returns its value without computing the argument. The new `compose(outer, inner)` applies inner first, so composing `outer(t) = t^2` with `inner(t) = t+1` gives 16 at 3. Ordinary calls still use their existing written-body path.

The design is docs/calculator-function-values-design.md. The review record is docs/calculator-function-values-reviews.md.

## Verification

The Release calculator and test project built against the existing Release symbolic library. The nine focused tests passed. The calculator file run covered composition, derivatives, held derivative evaluation, units and nested conversion. A separate file run reported both kinds of circular reference and continued to the next line.
