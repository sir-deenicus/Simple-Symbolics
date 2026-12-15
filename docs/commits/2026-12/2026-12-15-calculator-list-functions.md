# Calculator map and fold

Commit subject: feat(mathlang): add grouped lambdas and list functions

Map transforms a list and fold combines its entries in order. The list comes last in each call, so it can arrive through a pipe. For example, `[1; 2; 3] |> map(x -> x^2) |> fold((a, b) -> a+b, 0)` gives 14 without writing out each application.

The calculator already had unary lambdas, written lists for trace, and one way to resolve an ordinary call. Symbolic operations such as D still convert functions with one remaining parameter. A grouped lambda such as `(a, b) -> a-b` gives an ordinary call two parameters. A saved partial now accepts the remaining arguments together or one at a time. With `step(k, a, b) = a + k*b` and `twice <- step(2)`, both `twice(1, 3)` and `3 |> (1 |> twice)` give 7. A partial of an anonymous lambda retains the lambda body for its later call.

Map and fold resolve their callback once and check the same argument counts as ordinary calls. Map passes one entry and preserves its label and position. Fold passes the current accumulator before the entry and computes its seed even for an empty list. Comments stay in a mapped list and contribute no fold step. Each entry reaches the callback as written, so a callback that ignores its input can process `1 mod 0`. A callback failure reports the operation, the entry position including comments, and the original error. The dependency check follows a named callback through a saved partial as well as in a direct call.

A computed result is carried in a runtime expression node. Map uses that node to store each result and fold uses it to carry the current accumulator. The node prevents a computed symbol from becoming a fresh name lookup and prevents a computed number from becoming a written additive trace step. With `inc(t) = t+1`, the strict seed in `fold((a, b) -> a(b), inc, [2])` is a scalar symbol and fails when called. Supplying the lambda `t -> t+1` as the seed gives 3.

The test project checks direct calls and pipes with a 150-case integer property. Five examples cover callback arity and evaluation order, capture and partial application, labels and lazy arguments, dependency and unit errors, and the distinction between a scalar symbol and a function.
