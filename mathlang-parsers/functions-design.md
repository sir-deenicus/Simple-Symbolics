# Functions in mathlang

## The rule

A function call is a name followed by a parenthesized, comma-separated argument list. Parentheses otherwise only group. The rule is the same for built-ins and user-defined functions, and functions are tupled, not curried.

```
cos(0)
round(exp(5), 3)
gcd(12, 18, 30)
f(x, y) = x + y        definition
f(2, 3)                call
f(cos(0), 4)
```

Whitespace is allowed between the name and `(`, so `sin (0)` works. The language has no implicit multiplication, so `a (b + c)` is a call to `a`. If implicit multiplication is added later, calls will have to require `(` immediately after the name.

`log_b(x)` keeps its subscript form; the base is part of the name.

### Why commas and not juxtaposition

User functions used to be called by juxtaposition: `f 2 3`. In this language a space followed by letters means a unit: `2 m` is two metres and `4 in` is four inches. So `f 2 m` could be a call with two arguments or with one argument of 2 metres. Commas remove that ambiguity.

Switching also removed parser code that existed only for juxtaposed arguments: the `...Arg` parsers (`argAtom`, `parensArg`, `roundParserArg`, `functionParserArg`, `logParserArg`, `variableWithUnitArg`) and the lookahead in `variableWithUnit`. Those parsers avoided consuming trailing whitespace because the whitespace separated arguments. Each argument is now an ordinary `expr`.

## Definitions

`name(p1, p2, ...) = body` defines a function. Definitions are recognised only at the start of a line, by the `statement` parser. Inside an expression the same text is an equation, so `solve for x in f(x, 1) = 3` solves the equation rather than redefining `f`.

Built-in names can't be redefined, so `cos(x) = 1/2` is an equation.

User functions are stored by name and looked up when called. Redefining `f` therefore changes every function that calls `f`.

## Built-ins

Ordinary built-ins are the rows of the `builtins` table in Parser.fs: name → `{ MinArgs; MaxArgs; Apply }`. Names are case-insensitive. Adding an ordinary built-in means adding a row; the parser doesn't change. `D`, `simplify` and `hold` have dedicated syntax and typed expression cases. Their names are also reserved against function redefinition. `D(x, expression)` takes the differentiation variable first, the order of the library's `Differentiation.D dx e`, and an assigned x is an error until `open x` removes the assignment.

The table also lists `sum`, `integrate`, `map` and `fold`. Their names are reserved, and Eval.fs implements them outside the `builtins` table, as it implements `compose`.

| Name | Arguments | Notes |
|---|---|---|
| `cos` `sin` `tan` `ln` `exp` `sqrt` `expand` `floor` `ceil` | 1 | |
| `simplify` | 1–2 | `simplify(expr)`, `simplify(expr, light/full/fuller)`; see below |
| `round` | 1–2 | `round(x)`, `round(x, digits)`; digits must be an integer |
| `gcd`, `lcm` | 2 or more | integers only; `Undefined` otherwise |
| `factor` | 1–2 | see below |
| `sum` | 3 | `sum(lo, hi, f)`; see below |
| `integrate` | 2 or 3 | `integrate(x, expression)` or `integrate(a, b, f)`; see below |
| `map` | 2 | `map(f, xs)` |
| `fold` | 3 | `fold(f, initial, xs)` |

`sum` and `integrate` read the function operand through the formula conversion that D and simplify use, and a function operand is any unary function: a lambda, a named one-parameter function or a partial with one argument left. The function's parameter is the bound variable, so `sum(1, 10, k -> k^2)` is 385 and `integrate(0, 1, x -> x^2)` is 1/3. The bounds come first and read the outer scope, so `square |> sum(1, 3)` is 14. A call to `integrate` with two arguments is the indefinite integral `integrate(x, expression)`, which takes the variable first and works as `D(x, expression)` does: an assigned x is an error, an equation has each side integrated, and a function gives a function.

`sum` returns a closed form when every summand of the expanded body has one, such as `n*(n + 1)*(2*n + 1)/6` for `sum(1, n, k -> k^2)`. Otherwise integer bounds at most 10,000 terms apart give the written-out sum, more terms give an error, and symbolic or infinite bounds keep the sum held. The limit is Core's `Expression.unrollTermLimit`, and `Expression.simplify` also keeps a sum or a product over more terms held. A numeric bound must be an integer. A definite integral is the antiderivative's difference at the bounds only when the integrand is continuous for every real value and every divisor the integrator introduces is a nonzero number. Any other definite integral stays held, such as `integrate(-1, 1, x -> 1/x^2)`. Sums and integrals run under the session's time limit and return the held form when the limit expires.

`factor(n)` on an integer gives its prime factorization, as long as n is within int32 range; larger integers come back unchanged. `factor(p)` with one variable splits off a linear factor for each rational root (`Solving.Polynomial.factor`) and keeps the rest of the polynomial whole: `factor(2*x^2 - 2)` is `2*(x - 1)*(x + 1)`, and `x^2 + 1` stays as it is. `factor(p)` with several variables only pulls out the factor common to every term after expansion: `factor(x^2*y + x*y^2)` is `x*y*(x + y)`. When no factor is common to every term, `factor(p)` is an error that suggests `factor(p, x)`, which treats p as a polynomial in x.

A call with more arguments than the function accepts is an error. A call below the required count gives a partial.

### Simplification modes

`simplify(expr)` keeps the standard `Expression.simplify` behavior. The optional second argument selects an existing core simplification level through the `Expression.simplify` member:

| Call | Core level | Core operation |
|---|---|---|
| `simplify(expr)` | `Default` | `Expression.simplify` |
| `simplify(expr, light)` | `Low` | `Expression.simplifyLite` |
| `simplify(expr, full)` | `Mid` | `Expression.fullSimplify` |
| `simplify(expr, fuller)` | `High` | `Expression.fullerSimplify` |

The mode is a case-insensitive, complete keyword in the second argument position. The parser reads the keyword before variable or unit lookup. A binding such as `full <- 7`, a function parameter named `full`, or `defunit:full` therefore cannot change the mode. `fuller` is distinct from `full`; a longer name such as `fullerExtra` is invalid. Other argument positions keep their ordinary expression syntax. Unknown modes and calls with fewer than one or more than two arguments are errors.

`Simplify(level, body)` stores the selected core level and one data expression. Substitution, dependency tracking and custom-unit discovery traverse the body. Both evaluators apply the selected core operation. Simplification accepts only dimensionless values; a unit-bearing value reports `simplify: unit-bearing arguments are not supported`.

`full` uses the existing core pipeline for structural cleanup, seal removal, square-root simplification, denominator-base unification, rationalization and algebraic expansion. `fuller` applies trigonometric simplification before that same pipeline. Algebraic expansion can produce many terms and consume substantially more time and memory for large products of sums. These modes expose the existing core behavior without a new simplification algorithm.

## Errors

`eval` returns errors raised with `failwith` as an `EvaluationError` result instead of throwing, so the commandline-calc REPL keeps running after an argument-count error or an unknown function. `parse` returns parse errors. The file runner reports parse errors, `EvaluationError` results and `failwith` errors raised while formatting as line errors.

## Partial calls

A call with fewer arguments than its function requires is a partial. The partial keeps the supplied arguments in order and waits for the remaining ones. Pass the remaining arguments together or one at a time. After `step(k, a, b) = a + k*b` and `twice <- step(2)`, both `twice(1, 3)` and `3 |> (1 |> twice)` give 7. The partial `gcd(12)` waits for one more integer and `18 |> gcd(12)` is `gcd(12, 18)`. The required count of a table built-in is its MinArgs, and the required count of a user function is its parameter count. A call that supplies the required count is complete, even when it leaves out optional arguments, such as `round(3)`. docs/calculator-trace-design.md describes partial calls together with lambdas, the `|>` pipe, lists and trace.

- A function value reports its argument count. A unary function prints `a function of one argument; pipe a value into it with |>`.
- Arguments are fixed from the left, as in F#. `D`, `applyToLeft` and `applyToRight` take the library's order, so a partial such as `D(x)` fixes the setting and the pipe supplies the data. `round`, `factor` and `simplify` keep the value first, so a step that sets their option can use a placeholder, such as `round(_, 2)` or `simplify(_, full)`, or a lambda.
- `gcd` and `lcm` require two arguments, their MinArgs.

## Call placeholders

A partial call fixes only leading arguments. A placeholder leaves any argument of a call open: `_` marks a whole argument left open in `name(...)`, and the call becomes a function of its open arguments from left to right:

```
round(_, 2)                        one argument: rounds to 2 places
f(2, _)                            fixes the first argument
f(_, 3)                            fixes the second argument
f(_, 2, _)                         two arguments, bound left to right
gcd(12, _)                         one argument, though gcd takes any number
simplify(_, full)                  one argument: simplifies in full mode
[1.234; 5.678] |> map(round(_, 2)) placeholder belongs to round
```

`_` is allowed only as a whole argument of a call written `name(...)` (user functions, table built-ins, named built-ins such as `map`, `fold`, `compose`, `D`, `sum` and `integrate`, and the first argument of `simplify`). The placeholder belongs to the call whose argument list holds it. `1_000` still reads as a number.

The parser rewrites a call with placeholders into the existing `Lambda`, using generated names `_1`, `_2`, … (`SourceName = None`). `Expr` gains no placeholder case, and `Types.fs` and `Eval.fs` do not change. Wrapping the call defers substitution to application and avoids variable capture: with `f(x, y) = x + y`, `h <- f(y, _)` stores `_1 -> f(y, _1)`, and `h(3)` replaces `x` and `y` in one pass to give `y + 3`.

The placeholder function's argument count equals its number of placeholders. Missing trailing arguments stay governed by the partial-call rule inside the wrapped call: for a three-parameter `f`, `g <- f(_, 2)` takes one argument, `g(1)` returns the partial `f(1, 2)`, and `3 |> g(1)` gives `f(1, 2, 3)`. Forming a placeholder function evaluates nothing; given arguments follow the callee's ordinary evaluation timing at each application. `<-` names a placeholder call, and `3 |> f(2, _)` or `g <- f(2, _)` then `g(3)` applies it. Postfix calls such as `f(2, _)(3)` are not supported because calls follow a name.

`_` outside a whole call argument (such as bare `_`, `_ + 1`, `f(_ + 1, 2)`, `2^_`, `[_; 1]`, generated names such as `f(_1)`, and the subscript logarithm `log_2(_)`) fails at parse time with `_ can only be a whole argument of a call, such as round(_, 2); write a lambda for anything else, such as e -> e + 1`. Two positions keep their own diagnostics as exceptions to that message: a bare pipe step such as `3 |> _` reports FParsec's generic parse error, and `simplify(x, _)` reports `Expecting: simplify mode: light, full, or fuller` because the mode is a keyword outside the placeholder grammar. `log_2(2, 3)` keeps its named-call fallback, and `log_2(_, 3)` is the placeholder form of that named call. `D` and `hold` keep their parse-time checks on the rewritten argument list, so `D(2, _)` and `hold(_, 2)` fail at parse time.

## Lambdas and list operations

A lambda is `x -> expression` or a parenthesized group of distinct parameters such as `(a, b) -> a-b`. A group takes its arguments in one call. After `combine <- (a, b) -> a-b`, `combine(10, 3)` and `3 |> combine(10)` both give 7. An explicitly nested lambda, such as `a -> b -> a-b`, takes one argument and returns another function. Substitution replaces the group's parameters together and renames a binder when a replacement would capture a free name.

`map(f, xs)` requires a function callable with one argument and returns a list in source order. It preserves each entry's label and copies comments without calling the function. `fold(f, initial, xs)` requires a function callable with two arguments. Each call receives the current accumulator first and the entry second. The initial value is evaluated once, and each callback result supplies the next accumulator. Comments and labels contribute no fold data. For example, `fold((a, b) -> a-b, 10, [3; 2])` gives 5. An empty list maps to an empty list and folds to the initial value.

The list comes last and a pipe can supply it. This calculation gives 14.

```
[1; 2; 3] |> map(x -> x^2) |> fold((a, b) -> a+b, 0)
```

A complete call resolves the callback once and checks its count before evaluating the list or seed. A partial call waits until the remaining arguments arrive. For example, `map(gcd, [])` fails the count check and `map(gcd(12), [8; 9])` gives `[4; 3]`. The callback position uses ordinary call-target lookup. A bare callback name such as `map(g, xs)` calls the function `g` directly when `g` has no variable binding; use a lambda such as `map(t -> g(t), xs)` when `g` is shadowed by a variable.

The callback receives each source entry as syntax. For example, `map(x -> 7, [1 mod 0])` gives `[7]` because the callback ignores its argument. A failing entry stops the operation and reports its one-based position, counting comments, with the original error. The seed and callback results can be scalars, equations, functions, formulas or lists. A seed or result that needs unit or date evaluation gives an operation error. A terminal statement such as solve cannot supply a value.

A source list prints as written. A mapped list prints its computed entries with their labels and comments. A trace can apply functions produced by map. A computed number in a mapped list remains a value, so the trace's additive shorthand applies only to numbers written as steps. An assignment containing map or fold remains live and recomputes after a binding it reads changes.

## One copy

Types.fs, Parser.fs and Eval.fs are the only copy of the calculator. Its behaviour is tested in tests/Simple-Symbolics.Tests, and a change needs no matching edit elsewhere.
