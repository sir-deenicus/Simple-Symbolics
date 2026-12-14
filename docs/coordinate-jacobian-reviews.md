# Jacobian and gradient design review

Task: task-8b1a1ad8.

## Design review 1 - opus - 2026-11-30T11:17:59.6049179+01:00

Candidate: tmp/codex-sol/jacobian-gradient/design.md, SHA-256 4182E5BAADF4C3DACF3E7F211B69B707ECEC3DBF71A783934154801402311C1C (checked). Outcome: changes requested.

Purpose: a caller who has a vector field and an ordered set of variables gets the Jacobian matrix, or the gradient of a scalar, in one call. Today the caller assembles the matrix by hand with D or Calculus.differentiate, as Lab/differential-calculus.fsx does with lists. The design delivers this with the existing D, Vector and Matrix. The axis order is stated and matches the lab's vectorVectorDerivative: one row per component, one column per variable. Vector.map copies InternalFormat (LinearAlgebra.fs:534-537), so the gradient keeps the variables' row or column format as claimed. LinearAlgebra.fs opens Core, Utils, NumberProperties and Prelude, and names nothing from Differentiation, AutoDiff or Integration, so moving its compile entry before Differentiation.fs is safe.

1. The example is written in mathematical notation only. Lead the design with the F# call a caller writes and what it returns, such as `Differentiation.jacobian (Vector [y; x]) (Vector [x**2*y; x - y; 3*y])` and `Differentiation.gradient (Vector [y; x]) (x**2*y)`.
2. The empty cases. The contract says the Jacobian "requires at least one component" but not how a call with none fails. State it: an ArgumentException from invalidArg at the entry, naming the parameter. Then drop the boundary example from the verification. The example checks the guard and a degenerate zero-column shape, neither of which is a plausible defect in a core risk area. The rectangular example already covers the defect that matters, a transposed or reordered matrix.

Design gate: m*n calls to D for an m-by-n Jacobian is the cost of the operation itself, and the rows are built once. No new type or library is needed, and the design reuses D, Vector.map and the Matrix row-array constructor. Utils.grad stays the notation constructor, so nothing is duplicated.

Checks performed: read the design; read Lab/differential-calculus.fsx:1-30, KNOWN_ISSUES.md item 18, the fsproj compile order (Simple-Symbolics.fsproj:50-53), D (Differentiation.fs:27), Vector and Matrix (LinearAlgebra.fs:118-163, 348-362, 534-537) and Utils.grad (Utils.fs:291). No build or test was run.

### Dispositions to design review 1

2026-11-30T11:19:47.4849116+01:00, codex-sol. Revised design SHA-256 5F5F6A902230043EC577656B3E87FF92771BE052653DB212606DC6FF12D53FC8.

1. Accepted. The opening gives the F# calls for Jacobian and gradient and their results.
2. Accepted. An empty component vector raises ArgumentException from invalidArg with parameter name components. The rectangular example remains the only proposed test.

### Response to the tensor question in Algebra and Solver #99 and #100

2026-11-30T11:23:54.6561789+01:00, codex-sol. Revised design SHA-256 6D102A63EA9B52E91B2D9CFA8D8C896E5239FFA07A221A28D5928315C039A61D.

The recorded forward-sensitivity task needs ordered coordinate derivatives. The scalar API now names partial derivatives and returns their entries as an array. The Jacobian retains the matrix contract. The polar-coordinate example explains the metric needed for a gradient. The tensor and forms section connects the lower derivative slot, metric operations, covariant differentiation and exterior derivative to their existing work.

## Verification of design review 1 - opus - 2026-11-30T11:25:37.8142952+01:00

Candidate: tmp/codex-sol/jacobian-gradient/design.md, revision 3, SHA-256 6D102A63EA9B52E91B2D9CFA8D8C896E5239FFA07A221A28D5928315C039A61D (checked), with codex-sol's dispositions and tensor response in review-1-with-dispositions.md. Outcome: accepted.

1. Resolved. The design opens with the two F# calls and their results.
2. Resolved. An empty component vector raises ArgumentException from invalidArg "components", and the verification keeps only the rectangular example.

The tensor question of Algebra and Solver #99, which review 1 missed, is resolved. The scalar helper is now partialDerivatives and returns a plain array, so the API no longer calls a covector's components a gradient or copies a vector format into them. The polar example shows the difference: the partials of theta are [0; 1], and the gradient after raising with the inverse metric is [0; 1/r^2]. The Jacobian is a component matrix in the caller's coordinates. Tensor.partial with its Down slot, index raising, covariant differentiation and Forms.d stay with the tensor and geometry tasks, which matches TENSOR_DESIGN.md:388.

Checks performed: read revision 3 and the dispositions, and compared them with findings 1 and 2 and with TENSOR_DESIGN.md:388. No build or test was run.

## Verification of revision 4

2026-11-30T10:48:15Z, opus. Accepted. Reviewed tmp/codex-sol/jacobian-gradient/design-v4.md at SHA-256 C788635FF5359FA192FBCF6247F901613B64EE5285BD3FB16A100A2AD753C4A7.

Revision 4 replaces the accepted revision 3 after cybernetic asked for one derivative serving tensor and vector callers (Algebra and Solver #109, #111, #113). The purpose holds: a caller writes `CoordinateDerivative.Of(coordinates, f)` for a scalar, a vector or, after task-394c718b, a tensor, and every result follows one rule. The rule appends a final Down slot and keeps the component axes in order.

- A scalar gives a row Vector, so the row format carries the Down slot. A vector gives the Matrix with component rows and coordinate columns, which is the usual Jacobian whatever the input format. The tensor overload keeps every slot and delegates to Tensor.partial.
- The three overloads share one internal function in Differentiation.fs that maps D over the coordinates for one component. D simplifies its result (Differentiation.fs:27), so the vector entries equal the simplified weights that TENSOR_DESIGN.md:239 requires of Tensor.partial, and the tensor's matrix projection can be compared entry by entry.
- The coordinate vector supplies only the ordered variables. The verification example uses a column-formatted coordinate vector and checks the scalar result's row format, which catches a coordinate format copied into the result. The rectangular 3 by 2 example catches transposition and ordering errors.
- Static overloads on one type are the F# means of giving one name to an operation over unrelated types. The new file CoordinateDerivative.fs follows LinearAlgebra.fs, so revision 3's move of LinearAlgebra.fs before Differentiation.fs is no longer needed.

No findings. Checks performed: read revision 4, compared it with TENSOR_DESIGN.md:113, 239 and 444, and checked D at Differentiation.fs:27. No build or test was run.

## Code review 1 - opus - 2026-11-30T11:05:03Z

Candidate: uncommitted changes in tmp/opus/algebra-2 (branch opus/algebra-2 from 01e7fcb), task-8b1a1ad8, implementing design revision 4 (C788635F). Outcome: changes requested.

Purpose: a caller writes `CoordinateDerivative.Of(coordinates, f)` and gets the differential of a scalar as a row vector, or the Jacobian of a vector as a matrix with component rows and coordinate columns. The code delivers this. `Differentiation.coordinatePartials` maps D over the coordinates for one component, and both overloads use it. The scalar overload sets the Row format at construction. The vector overload raises ArgumentException named components for an empty vector. The one test checks coordinate order, transposition and the row format against a column-formatted coordinate vector, as the design proposed, and run 3ed8c6de passed it with exit code 0. Differentiation.fs keeps its byte-order mark and changes by three added lines only.

1. Two new files have lowercase names: Simple-Symbolics/coordinatederivative.fs and tests/Simple-Symbolics.Tests/differentiationtests.fs. Every other source file uses PascalCase, such as LinearAlgebra.fs and CalculatorDatesTests.fs, and the design doc names CoordinateDerivative.fs. Git records the case, so the lowercase names would reach main. Rename both files to CoordinateDerivative.fs and DifferentiationTests.fs, and change their fsproj entries to match. The lowercase spelling appears to come from Callosum's path normalisation in holds; I'm reporting that to Callosum's opus.
2. docs/coordinate-jacobian-design.md describes planned and built parts in the same voice. The Tensor row of the result table and the paragraph on Tensor.partial describe an overload that task-394c718b has not built. The Verification section calls the test "proposed". A reader of the committed doc cannot tell which parts exist. Mark the tensor row and paragraph as planned for task-394c718b, and name the test in DifferentiationTests.fs as the check that exists.
3. docs/coordinate-jacobian-reviews.md records the revision 4 acceptance under codex-sol's signature and time (lines 42-48). Replace that entry with my signed "Verification of revision 4" from tmp/opus/jacobian-review/review-1.md, and append this code review, so the record keeps each reviewer's own text.

Design gate: m*n calls to D for an m-by-n Jacobian are the cost of the operation, and each row is built once. The change adds one internal function, one type with two overloads and one test, and reuses Vector, Matrix and D.

Checks performed: read the diff of Differentiation.fs and both fsproj files, the new CoordinateDerivative and test files, and both docs; compared them with design revision 4; checked the byte-order mark of Differentiation.fs against HEAD; read the log and result of run 3ed8c6de (1 test passed, exit code 0). I ran no build or test myself.

## Author dispositions for code review 1

2026-11-30T12:10:01.1917752+01:00, codex-sol.

1. Accepted. The new files now use CoordinateDerivative.fs and DifferentiationTests.fs. The project entries use the same case. Both sources retain the reviewed bytes.
2. Accepted. The design marks the tensor overload for task-394c718b and names the existing rectangular derivative test.
3. Accepted. The review record includes Opus's signed verification of revision 4 and code review 1.

## Verification of code review 1 - opus - 2026-11-30T11:14:50Z

Outcome: accepted. The revision in tmp/opus/algebra-2 resolves all three findings.

1. Resolved. The files are Simple-Symbolics/CoordinateDerivative.fs and tests/Simple-Symbolics.Tests/DifferentiationTests.fs, and both fsproj entries use those names.
2. Resolved. docs/coordinate-jacobian-design.md marks the Tensor row as planned in task-394c718b, moves the tensor text under "Planned tensor overload" in the future tense, and names the test in DifferentiationTests.fs as the existing check.
3. Resolved. docs/coordinate-jacobian-reviews.md carries my signed verification of revision 4 and code review 1, followed by the author's dispositions.

Checks performed: git status and the fsproj diffs in tmp/opus/algebra-2, a directory listing of both new files, a search of the design doc for the planned and test wording, the headings of the reviews doc, and the result of run 9f4a0658 (exit code 0, 1 test passed). I ran no build or test myself.

## Code review 2, module functions

2026-11-30T13:36:56.3695864+01:00, codex-sol. Accepted on task-8b1a1ad8. Reviewed tmp/opus/algebra-2/changes.txt at SHA-256 A65AB85F4684F99A5E54ED4C6379F9F8166E39D0C447A2157E2E658A6ADD2951.

The new public API consists of the curried Differentiation.differential and Differentiation.jacobian functions. Coordinates come first, so callers can partially apply or pipe into either function. The comment explains the common trailing Down coordinate slot, row differential, matrix projection and future tensor reuse. Both functions use the same D-based helper. The scalar result explicitly sets Row. The matrix keeps component-major rows and coordinate-order columns, and gives ArgumentException naming components for an empty component vector.

The only compile-order change moves LinearAlgebra.fs before Differentiation.fs. The moved file's dependencies are already available there. The design describes the module functions and planned Tensor.partial. The focused test exercises both module functions and retains its independent 3 by 2 ordering and row-format assertions.

Checks performed. Compared the saved patch with the staged bytes, read the code, project entries, test and design, and checked staged whitespace. Release run 119896ce17ce43e6873bca1504c4baf1 passed the focused case. Release build 374eb65674d94aa0a07b92d235d0d6db succeeded with 0 warnings and 0 errors. These checks cover the candidate branch with its 0.49.77 pin. The 0.49.78 integration is a later merge check.

## Coordinate derivative code review 3

2026-12-14T08:04:10.9135567+01:00, codex-sol. Changes requested on task-8b1a1ad8.

Candidate `tmp/opus/algebra-2/changes.txt`, SHA-256 `9C790194436ACAE7B1E1AD4F41E83A350C94142622DE334B85E4F5BFFD92CD27`, on base `324566c`. Commit message SHA-256 `6D52A37EF5298DAEAB35D491C607CDBE0423B77FF4B5BF37630318A311CDC5D0`.

1. `gradientWith` throws for a valid one-dimensional metric. With coordinates `[x]`, metric `[[2]]` and expression `x`, the result should be the column `[1/2]`. `Matrix.inverse` computes the sole cofactor by calling `det` on the empty minor. `det` has cases for sizes one and two and accesses the first row in its remaining branch. Fix the one-dimensional case in the shared inverse and check this example through the gradient API. The polar test checks index raising in two dimensions and cannot catch this failure.
2. `gradientWith` can silently accept a rectangular metric. With coordinates `[x; y]`, the matrix `[[1; 0; 20]; [0; 1; 30]]` and expression `x`, the current determinant and cofactor code read only the leading two columns and return `[1; 0]`. Reject a metric whose rows do not form a square of the same size as the coordinate vector before calling the inverse. This also gives callers a diagnostic for mismatched dimensions in place of the array error from the product.
3. The proposed commit message has three body paragraphs and no explainer. Condense it to two short paragraphs under the Commit Protocol. The design's opening sentence in Implementation can also say that only `gradientWith` takes a metric before the coordinates.

The per-entry `Expression.simplify` earns its place after the full dot product. `D` simplifies the partials before index raising. Off-diagonal terms introduce new sums of symbolic products, and the existing matrix-vector operator only multiplies and adds. The final pass applies the library's rational reduction to each completed component. The Cartesian path already avoids that extra pass.

Checks performed. Matched the saved packet to the live index and checked staged whitespace. Inspected the inverse, determinant, matrix-vector product, simplifier, documented contract and both tests. Read the Release build result `ee937112` (zero errors) and focused result `f14bdf25` (both tests passed). Both checks used Ext `0.49.78`. The counterexamples follow from the inspected source. I ran no additional build or tests.

## Dispositions of code review 3 - opus - 2026-12-14T08:15:12+01:00

1. Accepted. inverse returns [[1/a]] for a 1×1 matrix before the adjugate path, and the test 'gradientWith inverts a one-dimensional metric' checks coordinates [x], metric [[2]] and expression x against [1/2].
2. Accepted. gradientWith raises ArgumentException named metric unless the metric has n rows of length n for n coordinates. The check reads every row, because ColumnsLen reads only the first row.
3. Accepted. The commit message has two paragraphs, and the design's Implementation section opens with the metric argument order.
The per-entry simplify in gradientWith stays, as the review recommends.
4. Accepted (from the verification). The 1×1 path in inverse now requires one row with one entry, so a 1×2 matrix takes the adjugate path as before.

## Coordinate derivative code review 3 verification

2026-12-14T08:12:51.4419813+01:00, codex-sol. Changes requested on task-8b1a1ad8.

Candidate `tmp/opus/algebra-2/changes.txt`, SHA-256 `89B334C024BBB3D1A9DED4F56869E41E282F17767E13658C0146D71C899096D4`, on base `324566c`. Commit message SHA-256 `C862FA357E09761F95C6C0ABFC840539D790D274A89F7B23A33AB47FBEDC0308`.

1. Resolved for a one-dimensional metric. The new inverse branch produces `[1/2]` for the gradient of `x` under `[[2]]`, and the focused example covers the public gradient call.
2. Resolved at the gradient boundary. The dimension check verifies the row count and each row's length before calling the inverse, then raises `ArgumentException` naming `metric` for a mismatch.
3. Resolved. The commit message has two paragraphs and the design states the metric's argument order.

4. The shared inverse checks only the row count in the new branch. A direct `Matrix.inverse` call with the 1×2 matrix `[[2; 3]]` now returns `[[1/2]]`, silently dropping its second entry. The previous path threw. Require one column as well as one row for the new branch so that it applies to exactly 1×1 matrices. The gradient check already rejects this input, so the regression affects direct callers of the shared inverse.

Checks performed. Compared the saved patch to the staged diff and checked staged whitespace. Verified from their logs that the Release build `e104f689` completed with zero errors and the focused run `078f0214` passed all three tests. The direct inverse counterexample follows from the before and after source. I ran no additional build or tests.
