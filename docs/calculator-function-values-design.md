# Calculator algebra on function values

A calculator user can differentiate and simplify a function and still apply the result. For example, with `f(t) = t^2 + 1`, `slope <- D(t, f)` binds a function and `slope(3)` gives 6. The same works when f is assigned the lambda `t -> t^2 + 1`. The calculator also accepts `compose(outer, inner)`, with the outer function first, so `u |> compose(outer, inner)` gives outer(inner(u)).

## Ordinary functions and symbolic algebra

An ordinary calculator function keeps its body as written and uses the existing capture-avoiding substitution. A function used in a pipe, in a trace, in map or fold, or in another ordinary call keeps that behavior. For example, `e -> expand(e)` expands the expression supplied by the preceding step. The calculator does not build a library function just to call that step.

D, simplify, compose, sum and integrate ask for a symbolic formula when an operand is a function. The conversion applies the existing calculator function once to a fresh symbol and requires a dimensionless scalar expression as its result. The formula stores the parameter symbol and body. The evaluator builds a library function with `Utils.Fn.fxn` for application and composition. A function that gives an equation, a quantity, a date, a list or another function cannot be used as a scalar formula. An error evaluating the body remains the original error. The algebra result is a separate function value. The original definition remains available for ordinary calls.

The conversion applies only where the operation explicitly asks for formula algebra. A step such as `e -> expand(e)` may expand its eventual argument when called normally. Converting it explicitly to a formula means evaluating it at a symbolic input. That scalar formula cannot reproduce changes to the written form of future arguments.

### Name lookup

The new operand lookup gives an existing variable binding priority. If the operand is a bare unassigned name with a user-function definition, the operation uses that definition. For example, `D(t, f)` can refer to a declaration `f(t) = t^2 + 1`. After `f <- 9`, the same operand reads the number 9. Usual call-target precedence still applies to `f(3)`. Built-in names keep their existing behavior outside positions that apply them. An unbound name without a function definition remains a symbol in D and simplify. An unadorned name such as m or g is an ordinary variable; units appear after an amount or a conversion colon.

Formula conversion requires a function with one remaining parameter. The rule applies to a named function, a lambda and a partial. A function with several parameters can be partially applied down to one remaining argument or wrapped in a unary lambda. A grouped lambda used directly as an algebra operand gives an arity error. Map and fold use the ordinary call path and check whether their callbacks can complete with one and two arguments respectively.

The assignment dependency walk shares the new lookup positions. A possible bare function name in an algebra operand contributes the dependencies of that function's body alongside the usual variable dependency. Bounds use the value walk. Map and fold callbacks use the applicable argument walk. The walk visits a named function's body once. It follows stored partials through variable aliases without applying a function. A user call can choose an algebra step at runtime. If that step re-enters the conversion of an active named function, evaluation reports a circular evaluation.

### Capture and late lookup

The conversion substitutes a fresh, untypeable symbol for the formal parameter instead of masking a name in the evaluation scope. It keeps the source parameter name beside the internal symbol for D. Any names free in the body are looked up by the same rules as ordinary calls. A stored assignment keeps its existing live behavior. A later read can therefore rebuild the formula after a binding changes.

A function's internal parameter stays distinct from a free symbol that happens to have the same spelling as the source parameter. For example, with `helper(z) = t*z` and `f(t) = helper(t)`, `D(t, f)` differentiates with respect to f's argument. The free t from helper remains in the derivative function. Applying that derivative at 3 gives the free symbol t. Composition uses the same internal parameters. The library must substitute the outer parameter without turning its free symbols into inner parameters.

A lambda keeps its written parameter name when substitution renames its internal symbol. With make(a) = x -> a+2*x, D(x, make(x)) differentiates the lambda parameter and gives a function returning 2. The free x supplied as a remains distinct from the renamed parameter.

A symbolic formula value obtained from D, simplify or compose already carries the parameter and body. Later algebra operations reuse that formula.

D selects the internal parameter when the requested name matches the source parameter. Otherwise it differentiates with respect to that name as a free symbol. For example, given `f(t) = x*t` with x free, `byInput <- D(t, f)` gives `byInput(3) = x`, and `byFreeName <- D(x, f)` gives `byFreeName(3) = 3`. A unary partial over a generated parameter has no source parameter name. Every written differentiation name is then treated as a free symbol. When that symbol is absent from the formula, the result is a zero function.

## Operations

- `D(t, f)` on a function differentiates the formula body with `Differentiation.D` and keeps the same parameter for the result. The result must be ready to apply. Holding a derivative of the body and then using `Fn.toFn` would substitute the sample value into the derivative variable as well. D keeps the existing error for an assigned differentiation name. D on an expression or equation keeps its existing held result.
- `simplify(f, mode)` simplifies the body through the same bounded simplification path as a scalar expression. It rebuilds the function with the returned body. In particular, a body simplified to 1 gives a constant function, because simplifying the complete library function can erase the parameter and return the scalar 1.
- `compose(outer, inner)` uses the library's `Core.Fn.composeO1` for the unary formulas. It returns one formula with the inner function's parameter. The generic call rule makes `compose(outer)` a step that accepts an inner function.
- `eval` and trailing `?` evaluate held derivatives in an already constructed formula's body using `Differentiation.Dx`. For example, define `f(t) = D(x, t*x)` with x free. Then `held <- simplify(f)` constructs a formula whose body still holds the derivative. `ready <- held?` evaluates that body and `ready(3)` gives 3. The result stays callable.

A symbolic formula is still a function to the calculator. Its application uses `Core.Fn.toFn` for a dimensionless scalar argument. The lightweight simplifier reduces numeric results after substitution and preserves held derivatives. A constant formula returns its body without evaluating the argument. The line printer uses the existing function message. Applying the result shows the value.

## Limits

Formula algebra (differentiation, simplification and composition of functions) operates on dimensionless scalar bodies. Applying a formula in the quantity evaluator substitutes a quantity argument through `Units.replace`, such as `path(t) = t^2`, `slope <- D(t, path)` and `slope(3 m)` giving `6 m`. Dimensionless-only functions inside a formula body, such as `exp`, `sin` and `log`, accept dimensionless quantities such as `0 m/m` and raise an error when given a unit-bearing argument. `abs` preserves the argument's unit and display basis, and raising a quantity to `1/2` delegates to `Units.Sqrt`. A power with a unit-bearing base requires a finite numeric exponent and raises an error for a symbolic or unit-bearing exponent, while a dimensionless base accepts any dimensionless exponent.

`compose` becomes a reserved builtin name. A definition such as `compose(t) = t+1` no longer defines a user function. An assignment such as `compose <- 2` still binds a variable, as for other builtins. In `compose(outer, inner)` or as a bare pipe step, the builtin takes precedence.

## Placement and cost

The symbolic formula carries the internal parameter symbol, body and optional source parameter name. The formula and other calculator values are defined in `mathlang-parsers/Types.fs` because the runtime-only `Evaluated` expression case carries a computed value. Formula construction and evaluation remain in `mathlang-parsers/Eval.fs`. Scalar application builds a unary library function from these parts. Composition checks the library result once and stores the resulting symbol and body. The existing callable resolver recognizes the formula value. The normal arity and application path calls a small evaluator branch for applying the formula. When a formula uses its parameter, the quantity evaluator evaluates the argument as a quantity and substitutes that quantity into the formula body with `Units.replace`. When the argument is not a quantity, such as a temporal value, the quantity evaluator reports an error. Neither evaluator evaluates the argument of a constant formula.

Reuse the existing variable lookup, substitution, fresh-name helper, bounded simplifier and library function operations. D and simplify keep their existing parser nodes. Register compose with arity two through the existing named callable table. Add its name to the parser's existing reserved builtin set. The compiler and file runner still use the existing line evaluator. There is no second parser or second general evaluator. A conversion evaluates each operand body once per algebra call. Composition is one library substitution. The application checks symbol occurrence with `Core.containsVar` so it can skip an unused argument, and uses the ordinary evaluator for an argument it needs.

## Verification at the merge point

- A named `f(t) = t^2 + 1` gives a callable `D(t, f)` whose value at 3 is 6. Using the assigned lambda gives the same result. The result is callable both before and after `?`. The check catches a held derivative that substitutes 3 for t in the variable slot.
- `keep <- simplify(t -> 1)` and `(1 mod 0) |> keep` give 1. The check catches a collapsed function result or a constant that evaluates a discarded argument.
- With `helper(z) = t*z` and `f(t) = helper(t)`, applying `D(t, f)` at 3 gives the free t. The check catches capture of a free name that matches the source parameter.
- With `f(t) = x*t`, applying `D(t, f)` at 3 gives x and applying `D(x, f)` at 3 gives 3. The check catches selection of the internal parameter when a free symbol was requested, or selection of a free symbol when the source parameter was requested.
- For `outer(t) = t^2` and `inner(t) = t+1`, `both <- compose(outer, inner)` and `both(3)` give 16. The check catches reversed composition order.
- With `f(t) = x+t`, `x <- D(t, f)` fails as circular before binding x. The check catches a dependency walk that misses a named function in this new operand position.

The library calls were checked against the existing Simple-Symbolics build using MathNet.Symbolic.Ext 0.49.78 in F# Interactive, run `c3b1b4c791c4424bb8baa71752cd8f11`. Simplifying a whole constant function returned `Number 1N`. Applying a function with a held derivative before evaluating its body produced `Derivative(10, 3)`. Differentiating the body first and rebuilding the function gave 6 at 3, and a rebuilt constant derivative gave 0. `Core.Fn.composeO1` gave 16 at 3 for the composition above. The compiled Function values list passed all nine cases. The calculator file run also exercised nested conversion and checked that evaluation continued after a circular reference.
