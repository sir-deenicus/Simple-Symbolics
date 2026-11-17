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

Ordinary built-ins are the rows of the `builtins` table in Parser.fs: name → `{ MinArgs; MaxArgs; Apply }`. Names are case-insensitive. Adding an ordinary built-in means adding a row; the parser doesn't change. `D` and `simplify` have dedicated syntax and typed expression cases. Their names are also reserved against function redefinition.

| Name | Arguments | Notes |
|---|---|---|
| `cos` `sin` `tan` `ln` `exp` `sqrt` `expand` `floor` `ceil` | 1 | |
| `simplify` | 1–2 | `simplify(expr)`, `simplify(expr, light/full/fuller)`; see below |
| `round` | 1–2 | `round(x)`, `round(x, digits)`; digits must be an integer |
| `gcd`, `lcm` | 2 or more | integers only; `Undefined` otherwise |
| `factor` | 1–2 | see below |

`factor(n)` on an integer gives its prime factorization, as long as n is within int32 range; larger integers come back unchanged. `factor(p)` with one variable splits off a linear factor for each rational root (`Solving.Polynomial.factor`) and keeps the rest of the polynomial whole: `factor(2*x^2 - 2)` is `2*(x - 1)*(x + 1)`, and `x^2 + 1` stays as it is. `factor(p)` with several variables only pulls out the factor common to every term after expansion: `factor(x^2*y + x*y^2)` is `x*y*(x + y)`. When no factor is common to every term, `factor(p)` is an error that suggests `factor(p, x)`, which treats p as a polynomial in x.

A call with the wrong number of arguments is an error, for example "gcd expects at least 2 arguments, got 1".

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

`eval` returns errors raised with `failwith` as a `String` result instead of throwing, so the commandline-calc REPL keeps running after an argument-count error or an unknown function. `parse` returns parse errors as before.

## No currying

Calling a two-argument function with one argument is an error, not a partial application. Automatic currying fits this language poorly:

- A forgotten argument would print a function instead of an error, and in a calculator that is usually a typo.
- It fixes arguments from the left. The built-ins take the value first and the setting last (`round(e, 3)`, `factor(p, x)`), so the useful partial application fixes the last argument.
- `gcd` and `lcm` take any number of arguments, so `gcd(12)` has no fixed count to be missing arguments against.

To name a partial application, define it: `g(y) = f(2, y)`.

## Planned: placeholders

When partial application is needed, it will be explicit. `_` marks an argument left open, and the call becomes a function of the open arguments, in order:

```
round(_, 2)      one argument: rounds to 2 places
f(2, _)          fixes x
f(_, 3)          fixes y
gcd(12, _)       one argument, though gcd takes any number
```

`_` is allowed only as a whole argument of a call, so it is always clear which call it belongs to. `f(_ + 1, 2)` is an error and should be written as a lambda. `_` is free to use as a token because identifiers start with a letter, and `1_000` is still read as a number.

A call with placeholders becomes a function value that wraps the call: `f(y, _)` becomes `_1 -> f(y, _1)`. It must not substitute the given arguments into f's body straight away, because in a symbolic language that captures variables. With `f(x, y) = x + y`, early substitution turns `f(y, _)` into `y -> y + y`. Wrapping the call defers substitution to the full call `f(y, 3)`, where `substitute` replaces x and y in a single pass and gives `y + 3`. The generated names `_1`, `_2`, … can't be typed, so they can't clash with user names.

This needs:
- a placeholder case in `Expr`;
- a call whose target can be any expression, so `f(2, _)(3)` works;
- a function-value case in `ExpressionChoice`.

Naming a placeholder call, as in `g = f(2, _)`, needs an assignment operator, because `a = b` is an equation.

Until something takes a function as an argument, placeholders can't do anything a definition can't. They should arrive with the first higher-order built-in.

## Planned: higher-order functions

Most higher-order operations in a computer algebra system take an expression and the variable it binds, as `solve for x in` already does, and need no function values:

```
sum(k^2, k, 1, 10)
diff(x*sin(x), x)
integrate(x^2, x, 0, 1)
```

The result stays an ordinary expression. Function values are needed only to apply a function to many values: `map` and `fold` over lists (`[1, 2, 3]` would be the list syntax consistent with the comma rule), and user functions that take a function parameter.

1. **A name is treated as a function only when it's called.** Everywhere else it is a symbol. `twice(g, x) = g(g(x))` then works with nothing new: `twice(sqrt, 16)` substitutes g := sqrt, and the body `sqrt(sqrt(16))` looks up `sqrt` when it runs. `map(cos, xs)` works the same way, because `map` calls its first argument.
2. **Lambdas** for inline functions: `x -> x^2 + 1`, `(a, b) -> a*b`. Placeholders are shorthand for lambdas. The subtraction parser must reject `-` followed by `>`, so that `->` isn't read as minus.
3. **Still no automatic currying.** Every function value records its argument count: a user function or lambda from its parameters, a placeholder call from its placeholders, a built-in from MinArgs/MaxArgs. A higher-order built-in can then check the function it was given before starting; `fold` rejects a one-argument function immediately instead of failing partway through a list.
4. **`substitute` must rename lambda parameters.** With `adder(n) = x -> x + n`, `adder(2)` is `x -> x + 2`, but `adder(x)` would substitute n := x and give `x -> x + x`. When `substitute` reaches a lambda, it should rename the lambda's parameters to fresh `_n` names before substituting into the body.
5. **Calculus built-ins can accept either form.** Given a function value, `diff(f)` applies f to a fresh symbol, differentiates, and wraps the result back into a function: `diff(x -> x^3)` is `x -> 3*x^2`. `diff(expr, x)` keeps working on expressions, and the symbolic library underneath only ever sees expressions.

## Two copies

calc.fsx is a script copy of Types.fs, Parser.fs and Eval.fs, with tests at the bottom, so changes must be made in both places. The one intended difference is that `parse` throws in calc.fsx and returns a `Result` in Parser.fs.
