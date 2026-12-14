# Coordinate derivatives

```fsharp
let coordinates = Vector [y; x]
let differential = Differentiation.differential coordinates (x**2*y)
let jacobian = Vector [x**2*y; x - y; 3*y] |> Differentiation.jacobian coordinates
let polarGradient = Differentiation.gradientWith (Matrix [[1; 0]; [0; r**2]]) (Vector [r; theta]) (r**2 * sin theta)
```

The differential is the row vector `[x**2; 2*x*y]`. The Jacobian has rows `[x**2; 2*x*y]`, `[-1; 1]` and `[3; 0]`. The polar gradient is the column vector `[2*r*sin theta; cos theta]`.

A coordinate derivative keeps the component axes in order and adds a final `Down` slot for the coordinates. A gradient raises that slot to `Up` with the inverse metric. Each partial derivative is `Differentiation.D coordinate component`. The coordinate vector supplies only the ordered variables. Its display format has no effect on the derivative.

## Result shapes

| Input | Result | Coordinate derivative slots |
| --- | --- | --- |
| Scalar `Expression` to `differential` | Row `Vector<Expression>` with one entry per coordinate | `[Down]`, carried by the row format |
| Scalar `Expression` to `gradient` | Column `Vector<Expression>` of the partial derivatives | `[Up]` under the identity metric, carried by the column format |
| Metric `Matrix<Expression>` and scalar `Expression` to `gradientWith` | Column `Vector<Expression>` equal to the inverse metric times the differential | `[Up]`, carried by the column format |
| `Vector<Expression>` to `jacobian` | `Matrix<Expression>` with component rows and coordinate columns | For a column input `[Up; Down]`, or for a row input `[Down; Down]`. The matrix exposes the entries and shape. |
| Variance-bearing `Tensor<Expression>` to `Tensor.partial` (planned in task-394c718b) | `Tensor<Expression>` with the appended coordinate dimension | The input slots followed by `Down`. The tensor carries every slot. |

The row vector represents the differential of a scalar. For example, in polar coordinates `[r; theta]`, the derivative of `theta` is the row `[0; 1]`. Raising its index with the inverse metric gives the gradient with components `[0; 1/r^2]`. `gradientWith` performs that raising. `gradient` gives the same entries as `differential` in a column, which equals the raised differential only for the identity metric of Cartesian coordinates. A vector field's covariant derivative includes the connection as well as the coordinate partials.

An empty coordinate vector gives an empty row for a scalar and a matrix with zero columns for a nonempty vector. An empty component vector raises `ArgumentException` at entry with parameter name `components`. The existing matrix reads its column count from its first row.

## Implementation

Only `gradientWith` takes a metric, and the metric comes before the coordinates. The four module functions otherwise take the coordinates first: `differential` and `gradient` for a scalar, `gradientWith` for a metric and a scalar, and `jacobian` for a vector. A caller can therefore pipe a component vector into `Differentiation.jacobian coordinates`. Each function names its result type directly. All four functions live in `Differentiation.fs`. `LinearAlgebra.fs` compiles just before `Differentiation.fs`, so the vector and matrix types are visible there. `Differentiation.fs` also defines an internal function that maps `D` over an ordered coordinate array for one component.

`differential` constructs a vector from the resulting entries and sets its format to `Row` as part of construction. The constructor defaults to the current display format. `jacobian` maps the same function over its component array and constructs a matrix from the rows. Both functions reuse the existing containers and the derivative semantics of `D`. The matrix uses one array per row and makes one derivative call per entry.

`gradient` maps the same internal function over the coordinates and constructs a `Column` vector. `gradientWith` first raises `ArgumentException` with parameter name `metric` unless the metric has n rows of n entries for n coordinates. A rectangular metric would otherwise pass, because the determinant and cofactors read only the leading columns. `gradientWith` next multiplies the existing `Matrix.inverse` of the metric by the differential with the existing matrix-vector product. `gradientWith` then simplifies each entry, as `D` does, and constructs a `Column` vector. `Matrix.inverse` divides the adjugate by the determinant, so the metric must be nonsingular. The adjugate costs one determinant per entry, which suits the small metrics of coordinate systems. The cofactor of a 1×1 matrix has an empty minor, so `inverse` returns `[[1/a]]` directly for a matrix `[[a]]` of one row with one entry.

The type `CoordinateDerivative` gives overloaded static members for callers who prefer one name. `CoordinateDerivative.Of(coordinates, expression)` calls `differential`, and `CoordinateDerivative.Of(coordinates, components)` calls `jacobian`. `CoordinateDerivative.Gradient(coordinates, expression)` calls `gradient`, and `CoordinateDerivative.Gradient(metric, coordinates, expression)` calls `gradientWith`. The members only forward, in the same way as `Ops` in `Core.fs`. The type follows the module functions in `Differentiation.fs`.

The functions give the forward-sensitivity task a Jacobian in the existing matrix type.

## Planned tensor partial

Task-394c718b adds `Tensor.partial` when the weighted-relation tensor is available. `Tensor.partial` will apply the shared per-component function to stored weights, append the coordinate index to each key, and emit nonzero derivatives. The tensor can keep sparse storage because the shared function produces one component's coordinate entries at a time. The derivative slot order agrees with the conversions, metric operations and exterior derivative in `TENSOR_DESIGN.md`.

When `Tensor.partial` is available, a caller who needs variance at rank two can pass `Tensor.ofVector components` to it. The conversion will determine the input slot from the component vector's format.

## Verification

The test in `DifferentiationTests.fs` uses the rectangular Jacobian above with a column-formatted coordinate vector. The test checks the scalar's row format and all entries in caller order. The distinct entries, unequal axis lengths and column-formatted coordinates expose incorrect ordering, transposition and format propagation.

A second test computes `gradientWith` for `r**2 * sin theta` under the polar metric `diag(1, r**2)`. The partial derivatives are `2*r*sin theta` and `r**2 * cos theta`, and the inverse metric `diag(1, 1/r**2)` scales them to `[2*r*sin theta; cos theta]`. The test checks those entries and the column format. A gradient that skipped the inverse metric, or used the metric itself, would give a different second entry.

A third test computes `gradientWith` for `x` with coordinates `[x]` and metric `[[2]]`. The inverse metric `[[1/2]]` times the derivative `1` gives the column `[1/2]`. The test exercises the 1×1 case of `inverse`, which the two-dimensional polar test cannot reach.
