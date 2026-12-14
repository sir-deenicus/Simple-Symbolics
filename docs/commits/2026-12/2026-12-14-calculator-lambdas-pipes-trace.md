# Calculator lambdas, pipes, lists and trace

Commit subject: feat(mathlang): add calculator lambdas, pipes, lists and trace

A calculator user can now see a calculation step by step, and the trace never changes the calculation's answer. `trace 10 [-3; +3]` prints 10, 7 and 10, and gives 10. After `keep(t) = 1`, the line `trace ((1 mod 0) |> keep)` prints `1 mod 0` and then `1`, and gives 1, as the plain line `(1 mod 0) |> keep` does. The trace rests on three general features that the change also adds: lambdas with partial calls, the `|>` pipe and one list value.

## What existed

The calculator had named user functions only, such as `inc(t) = t + 1`. A function could not be a value, and a call with too few arguments was an error. The calculator had no pipe and no trace. The library's stepTracer traces a derivation by applying each step to the previous step's computed value. A trace built on stepTracer therefore computes `1 mod 0` and fails where the plain line gives 1.

The calculator read a derivative as `D(expression, variable)` and hid the variable's value inside the derivative. After `x <- 3`, the line `x^2` gave 9, and `D(x^2, x)?` gave `2*x`. The name x read as 3 outside D and as a symbol inside D, so one line could give x two values. A trace records one value for each step, and a step whose expression has two values cannot be recorded.

## What the change does

A lambda is new and is written `name -> body`, such as `e -> e - 3`. A lambda takes one parameter. A call with fewer arguments than its function requires is now a partial, which waits for the remaining arguments. `gcd(12)` is a partial, and a line whose value is a partial prints `a function of one argument; pipe a value into it with |>`.

The pipe is new. `x |> f` means the call that the pipe stands for, with the piped value after the written arguments, as in F#. `18 |> gcd(12)` therefore means `gcd(12, 18)`. A written number as a step adds itself, so `10 |> -3` gives 7. A section such as `/2` divides the value.

A list is a new value, written with semicolons, such as `[-3; +3]`. An entry may carry a label after a comma, and a string entry is a comment. A bare name entry is the name, as after `|>`, even when the name is also a unit, so after `g(t) = t + 1` the list `[g]` holds the function g and not one gram. A list keeps its entries unevaluated. Only trace reads a list, and a list used in arithmetic fails with `a list can only be read by trace so far`.

A trace is new and has two forms, `trace start list` and `trace (pipeline)`. `trace (e |> f |> g)` means `trace e [f; g]`. A trace step is anything that may follow `|>`. The ordinary evaluator computes a trace as the plain chain of calls, so the trace gives the plain calculation's answer or failure. The trace records a step's result only when the calculation computes that result. A step receives its input unevaluated, as any applied function does, so a step that never uses its input never computes the input. The block prints such an input as written, such as `1 mod 0` above. A failing step ends the trace with the plain failure and the step's position, such as `trace step 2: mod needs whole numbers and a positive modulus`. A trace of a calculation with units or dates prints its start and the line `steps with units or dates are not shown`. A trace prints its block only as a whole line or as the right side of an assignment. While a list is open, the REPL and the file runner join input lines into one statement.

`hold(e)` is new and keeps the numbers and assigned values in e as written, such as `hold(13*11*7*5*3)`, until a step such as `simplify` computes the product.

`open x` is a new statement that removes the assignment of x, so x becomes a free symbol. `trace` and `open` become reserved words.

D now refuses an assigned variable with `x is assigned; write open x to use x as a variable again`. D now takes the variable first, as the library's `Differentiation.D dx e` does. `D(y, x*y)?` gives x, and `D(x*y, y)` fails with `D expects the differentiation variable first: D(x, expression)`. `D(x)` is an ordinary partial, so `x^2 |> D(x)` means `D(x, x^2)`. MathNet.Symbolic.Ext 0.49.79 prints a held derivative with the variable first, such as `D(x,x*y)`. The calculator reads a printed derivative back as the same derivative, including a nested derivative such as `D(x,D(x,x*y))`. A printed power uses a superscript, such as `D(x,x²)`, which the calculator does not read.

The assignment cycle check now counts D's variable, so `x <- D(x, x^2)?` is refused as `x would be circular: x -> x`. The check also counts a user function's body wherever the function's name can be applied. With `use(f, t) = f(t)` and `combine(t) = y + t`, the assignment `y <- use(combine, 1)` is refused as circular.

A line that reads a variable bound to a solve now gives the solution. Before, after `answer <- solve for x in x = 2`, both the assignment line and a later line `answer` failed with `invalid unit expression`. The calculator now evaluates a bound variable's binding as a statement, so a read of an assigned trace whose final step solves also gives the solution and prints no block.

The REPL line editor drew the whole input on one console row. An input wider than the console, such as a long list recalled from history, put the cursor position past the last column, and the console raised an out-of-range error. The editor now draws the part of the input that fits after the prompt and scrolls that part to keep the cursor in view. The REPL also numbers `In` and `Out` from one counter, so a syntax error no longer shifts the prompt numbers apart.

The design is docs/calculator-trace-design.md, and the review record is docs/calculator-trace-design-reviews.md.

## Verification

The full test project passes 120 tests in Release, against 95 on master. The 25 new tests form the "Calculator trace" list: 23 example cases and two FsCheck properties of 150 cases each. The first property generates pipelines of one to three steps, including steps that ignore their input and a failing mod step. The property checks each trace's block and answer against a model built from the plain pipeline's prefixes. The second property checks that each generated pipeline equals its nested written call, and that `trace (pipeline)` equals `trace start [steps]` in block and answer. The generated steps include a user function g, whose name is also the unit gram. One example case parses the printed derivatives `D(x,x*y)`, `D(y,x*y)` and `D(x,D(x,x*y))` back to the same derivatives. The command-line calculator builds without errors. The scrolling editor was checked by working through a 112-character input in an 80-column console, and not by an interactive run.
