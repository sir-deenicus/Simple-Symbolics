# Interval Constraint Propagation

## Purpose

Interval propagation is a way to carry known restrictions through a symbolic
expression. It can infer:

- whether an expression is defined,
- the possible range of an expression,
- tighter domains for its variables,
- contradictions between constraints, and
- sign information needed by equation and inequality transformations.

The idea first explored in `propagatingOnIntervals.fsx` is broader than
computing a function's range. It is the beginning of a constraint solver that
works in both directions:

```text
input intervals -> expression -> output interval
input intervals <- expression <- required output interval
```

Forward propagation computes what outputs are possible. Backward propagation
uses a required output interval to restrict the inputs. These passes repeat
until no interval changes.

## Why Inequalities Need Deduction

Equation solving is often transformational: apply reversible algebraic
identities until the unknown is isolated. Inequality solving also has to
establish the hypotheses that make each transformation valid.

For example, solving `a*x < b` requires knowing whether `a` is positive,
negative, or zero. Clearing a denominator requires knowing that it is nonzero
and whether its sign reverses the comparison. Applying `ln`, `sqrt`, or an
inverse function requires domain and monotonicity facts.

This makes inequality solving resemble foundational analysis and geometry:
the result follows from a chain of certified consequences under accumulated
conditions. The algebraic rearranger performs local transformations; the
constraint system determines when those transformations are justified.

The intended solving loop is:

```text
assertions
-> propagate domains, intervals, and signs
-> choose a justified algebraic or monotonic transformation
-> add the resulting constraints
-> propagate again
-> stop at a fixed point, solution, contradiction, or required branch
```

## Current Solver Support

The following behavior is implemented in `Equations.fs` and `Solving.fs` and
covered by `Lab/inequality-smoke.fsx`.

### Assumptions and intervals

- Rational lower and upper endpoints.
- Open, closed, and unbounded endpoints.
- Intersection of multiple assumptions.
- Contradiction detection.
- Assumptions on variables or compound expressions.
- Limited symbolic relation assertions when the other side already has a known
  interval bound. For example, `x < b` and `b <= 5` refines `x` to `x < 5`.
- Predicate-expression assertions from `Utils`, such as `assumePredicate (x <. b)`.
- Strict sign inference for numeric expressions, assumed expressions,
  products, and integer powers where the sign is unambiguous.

### Affine inequalities

- Collect a focus variable from both sides, as in `2*x + 1 < x + 4`.
- Collect repeated variable terms.
- Handle symbolic coefficients when their sign is known.
- Reverse the comparison when dividing by a known negative coefficient.
- Reject unknown or possibly zero coefficient signs.
- Reject nonlinear residuals rather than returning an unsafe result.

### Rational inequalities

- Clear focus-dependent denominators when their strict sign is known.
- Handle reciprocal comparisons such as `1/x < 1/y` under sufficient
  assumptions.
- Leave focus-independent denominators in affine coefficients or constants.
- Reject denominator clearing when the sign is unknown or zero is possible.

### Monotonic functions

- Unwrap matching `exp` expressions.
- Unwrap matching `ln` expressions when both arguments are known positive.
- Unwrap matching `sqrt` expressions when both arguments are known
  nonnegative.
- Unwrap same-base logarithms when argument domains and the base range are
  known.
- Preserve order for bases greater than one and reverse it for bases between
  zero and one.
- Apply these rules recursively to supported nested expressions.

### Current limits

- No automatic propagation of domain or range consequences.
- No disconnected solution sets such as `x^2 > 4`.
- No general `x <> 0` constraint.
- No branch generation for unknown coefficient or denominator signs.
- No general relational constraint reasoning such as transitivity from `x < y`
  and `y < z`. Current symbolic relation support only derives one-sided
  interval refinements from already bounded expressions.
- No general nonlinear, polynomial, or trigonometric inequality solving.
- No provenance explaining which assumptions justified a result.

## Motivating Example

Consider:

```text
sqrt(ln(x))
```

The natural logarithm requires:

```text
x > 0
```

The square root requires its input to be nonnegative:

```text
ln(x) >= 0
```

Propagating that requirement backward through `ln` gives:

```text
x >= 1
```

Therefore the true domain of the composition is `[1, +infinity)`, which is
stronger than the domain obtained by examining `ln` alone.

If the input is also known to satisfy:

```text
1 <= x <= e^2
```

forward propagation gives:

```text
0 <= ln(x) <= 2
0 <= sqrt(ln(x)) <= sqrt(2)
```

The same mechanism discovers both domains and ranges.

## Relationship to Inequality Assumptions

`InEquality.Interval` already provides a conservative representation with:

- rational endpoints,
- open and closed boundaries,
- unbounded endpoints,
- intersection,
- contradiction detection, and
- assumptions attached to symbolic inequalities.

Interval propagation should build on this representation instead of creating a
second tuple-based interval type.

This should remain a `Simple-Symbolics` solver/domain concept. The underlying
MathNet Symbolics expression layer already has raw interval and piecewise
syntax, but inequality solving needs extra operational facts: open or closed
boundaries, unbounded sides, contradiction detection, sign classification, and
safe domain splitting. Those are solver responsibilities, not core symbolic
syntax responsibilities.

The current inequality solver consumes assumptions such as:

```fsharp
assume (gt x 0Q)
withIntervals [ x, InEquality.atLeast 1Q ]
```

Propagation should eventually produce the same kind of information. A derived
interval should be usable wherever an asserted interval is currently used:

- determining the sign of a coefficient,
- validating a logarithm or square-root domain,
- clearing a denominator,
- selecting whether a monotonic transformation preserves or reverses an
  inequality, and
- rejecting impossible expressions.

Assertions are initial facts. Propagation computes their consequences.

## What Propagation Enables

Propagation does not replace the existing rearranger. It supplies facts that
the rearranger currently requires the caller to state explicitly.

It should enable:

- automatic domain inference, such as `sqrt(u)` requiring `u >= 0`;
- backward domain inference, such as `sqrt(ln(x))` requiring `x >= 1`;
- forward range inference for compound expressions;
- automatic sign and nonzero proofs for coefficients and denominators;
- tighter bounds assembled from several asserted variables;
- earlier contradiction detection;
- repeated deduction until no bound can be tightened further; and
- solver transformations justified by derived rather than only asserted
  conditions.

For example, a known interval for `x` may establish the sign of `x - 1`,
which permits clearing a denominator. A required range for `sqrt(x / y)` may
propagate backward to constrain both `x` and `y`. This is the bridge from
local algebraic rules to analysis-style constraint reasoning.

Propagation remains conservative. It may return a wider interval than the
exact range, but it must never exclude a possible value.

## Core Operations

### Forward Image

Given intervals for an operation's inputs, compute an interval containing
every possible output.

Examples:

```text
x in [1, 4]       => sqrt(x) in [1, 2]
x in [0, 2]       => exp(x) in [1, e^2]
x in [2, 3]
y in [4, 5]       => x + y in [6, 8]
```

The result must be an enclosure. It may be wider than the exact range, but it
must never exclude a possible value.

### Backward Preimage

Given a required output interval and intervals for the other inputs, restrict
an operation's inputs.

Examples:

```text
exp(x) in [1, e^2]       => x in [0, 2]
sqrt(x) <= 3             => x in [0, 9]
x + y <= 10, y in [3, 4] => x <= 7
```

Backward propagation does not need to solve an entire equation. Each operation
only needs a local transfer rule.

### Intersection

Every newly inferred interval is intersected with the interval already known
for that expression:

```text
known:   x in [0, 10]
derived: x in [3, 7]
result:  x in [3, 7]
```

An empty intersection is a contradiction.

### Fixed Point

One forward and one backward pass may not be enough. Tightening one node can
allow another node to tighten in return.

Propagation therefore repeats until:

- no interval changes,
- a contradiction is found, or
- an implementation-defined iteration limit is reached.

For the initial monotonic subset, convergence should normally be quick.

## Proposed Model

The expression tree should remain the source of structure. A separate
`Composer` tree is unnecessary and risks disagreeing with the actual
expression.

A propagation state can map expressions to their currently known intervals:

```fsharp
type IntervalState = Dict<Expression, InEquality.Interval>
```

Each supported operation provides local transfer behavior:

```fsharp
type UnaryTransfer =
    { Domain: InEquality.Interval
      Forward:
        InEquality.Interval ->
        InEquality.Interval
      Backward:
        output: InEquality.Interval ->
        input: InEquality.Interval ->
        InEquality.Interval }
```

Binary operations need both input intervals during backward propagation:

```fsharp
type BinaryTransfer =
    { Forward:
        InEquality.Interval ->
        InEquality.Interval ->
        InEquality.Interval
      BackwardLeft:
        output: InEquality.Interval ->
        right: InEquality.Interval ->
        InEquality.Interval
      BackwardRight:
        output: InEquality.Interval ->
        left: InEquality.Interval ->
        InEquality.Interval }
```

The exact API can remain internal until the supported rules stabilize.

## Initial Trustworthy Scope

### Unary Functions

Start with functions that are continuous and monotonic on their full real
domain:

| Function | Domain | Range | Direction |
| --- | --- | --- | --- |
| `exp(x)` | all reals | `(0, +infinity)` | increasing |
| `ln(x)` | `(0, +infinity)` | all reals | increasing |
| `sqrt(x)` | `[0, +infinity)` | `[0, +infinity)` | increasing |
| `log_a(x)`, `a > 1` | `(0, +infinity)` | all reals | increasing |
| `log_a(x)`, `0 < a < 1` | `(0, +infinity)` | all reals | decreasing |

This scope aligns with the monotonic inequality transformations already
implemented.

### Arithmetic

Add arithmetic incrementally:

1. Addition and subtraction.
2. Multiplication when signs are known.
3. Division when the denominator interval excludes zero.
4. Integer powers on domains where their behavior is unambiguous.
5. Affine expressions assembled from the above.

Multiplication and division require care because endpoint ordering depends on
signs. Division across an interval containing zero is not a single interval
operation and must be rejected or branched.

## Example Across Several Variables

Suppose:

```text
x in [0, 10]
y in [2, 4]
z = sqrt(x / y)
z <= 1
```

Backward propagation gives:

```text
sqrt(x / y) <= 1
x / y <= 1
x <= y
```

Since `y <= 4`, this tightens:

```text
x <= 4
```

Forward propagation can then recompute a tighter range for `x / y` and `z`.
This is where fixed-point iteration matters: information derived at one node
improves another node in a later pass.

## Domains Are Constraints

Function domains should not be passive metadata. Applying a function creates a
constraint on its argument:

```text
ln(u)   => u > 0
sqrt(u) => u >= 0
1/u     => u != 0
```

For `ln(cos(x))`, propagation first produces:

```text
cos(x) > 0
```

Representing the exact preimage of that condition requires a union of periodic
intervals. The initial implementation should recognize that this is beyond a
single interval and stop conservatively rather than return a false answer.

## Why Trigonometric Functions Come Later

Functions such as `sin` and `cos` are not globally monotonic or injective.
Their inverse images are generally disjoint and periodic.

For example:

```text
cos(x) > 0
```

does not produce one interval over the real line. It produces infinitely many
intervals. Applying `arccos` also assumes a principal branch and cannot be used
as a general inverse of `cos`.

There are two safe future approaches:

1. Require an asserted interval on which the function is monotonic.
2. Introduce interval unions and branch-aware preimages.

The first approach should come before the second.

## Future Representation

A single interval cannot express:

```text
x < -2 or x > 2
```

Nor can it express a nonzero assertion:

```text
x != 0
```

Both require a union:

```fsharp
type IntervalSet = InEquality.Interval list
```

This is not a replacement for the idea that an interval is already a set. It is
the finite union layer over connected interval pieces. A single
`InEquality.Interval` represents one connected subset of the real line;
`IntervalSet` represents zero or more such subsets.

`IntervalSet` should live next to `InEquality.Interval` rather than in the
underlying MathNet Symbolics expression model. It is part of solver
bookkeeping: it preserves exact solution domains, excluded points, and branch
preconditions while the symbolic expression tree stays unchanged.

Interval sets should be normalized so that they are:

- ordered,
- nonempty,
- non-overlapping, and
- merged when adjacent boundaries permit it.

An interval set enables:

- disjoint polynomial solutions,
- reciprocal domains,
- periodic-function branches,
- sign branching, and
- exact preimages for more operations.

It also increases complexity substantially, so it should not be required for
the first propagation engine.

## Layering Decision

Only concepts that need to be general symbolic syntax should be promoted to the
underlying expression layer. `IntervalSet` does not currently meet that bar. It
is an operational structure for inequality solving, interval propagation, and
domain reasoning.

The intended layering is:

```text
MathNet Symbolics Expression
  symbolic syntax: variables, functions, raw intervals, predicates, piecewise

Simple-Symbolics InEquality.Interval
  one connected solver interval with open/closed and unbounded endpoints

Simple-Symbolics InEquality.IntervalSet
  finite normalized union of solver intervals

Simple-Symbolics branch or piecewise result
  conditional solver answers under separate assumption states
```

Piecewise definitions are still important. They are the natural carrier for
conditional symbolic results. `IntervalSet` carries disconnected value domains.
They should cooperate without forcing either concept into core expression
syntax prematurely.

## Interval Sets, Piecewise Results, and Branches

Adding an `IntervalSet` container is mechanically straightforward. Making it
trustworthy throughout the solver is a larger change because every operation
must preserve:

- normalized ordering and merging of interval pieces;
- open and closed endpoints;
- intersection and emptiness;
- arithmetic and reciprocal behavior across every piece;
- discontinuities and excluded points; and
- the distinction between exact sets and conservative enclosures.

An interval union answers which values one expression may take:

```text
x^2 > 4  =>  (-infinity, -2) union (2, +infinity)
```

A piecewise or conditional result records different answers under different
assumptions:

```text
a*x < b

a > 0  => x < b/a
a < 0  => x > b/a
a = 0  => all x or no x, depending on b
```

These features are related but distinct. `IntervalSet` represents disconnected
values. Branching creates separate constraint states, each with its own
assumptions and result. Both are needed for general inequality solving.

For the initial branch representation, prefer a solver-owned result type over
changing the global expression model. A branch can later render through the
existing piecewise DSL when its result is naturally an expression.

## Provenance and Explanations

Eventually, inferred bounds should record why they exist:

```text
x >= 1
because sqrt(ln(x)) requires ln(x) >= 0
and ln is increasing
```

A minimal provenance record might contain:

```fsharp
type Derivation =
    { Expression: Expression
      Previous: InEquality.Interval option
      Refined: InEquality.Interval
      Reason: string }
```

This is useful for debugging, solver traces, and user-facing explanations.
It should be added after transfer rules are correct, rather than mixed into
their first implementation.

## Correctness Principles

The propagation engine should follow these rules:

1. Never narrow an interval without a valid transfer rule.
2. Reject unsupported discontinuities instead of silently crossing them.
3. Preserve open and closed boundaries exactly.
4. Treat undefined points as domain constraints.
5. Distinguish an exact result from a conservative enclosure.
6. Require sign knowledge before sign-sensitive arithmetic.
7. Avoid applying an inverse unless the relevant branch is injective.
8. Report an empty intersection as a contradiction.
9. Terminate safely if fixed-point iteration does not stabilize.

## Implementation Plan

This section is also the implementation tracker. Completed items describe the
current base; unchecked items are the planned progression.

### Existing Foundation

- [x] Rational open and closed intervals.
- [x] Assumption intersection and contradiction detection.
- [x] Conservative strict-sign inference.
- [x] Affine solving across both sides.
- [x] Symbolic coefficients with asserted sign.
- [x] Rational clearing with asserted denominator sign.
- [x] Reciprocal transformations under sufficient assumptions.
- [x] Supported monotonic function transformations.
- [x] Limited symbolic relation assertions from bounded expressions, such as
  `x < b` plus `b <= 5` implying `x < 5`.
- [x] Predicate assertion bridge from `Utils` comparison expressions.
- [x] Executable inequality smoke tests.

### Phase 1: Interval Primitives

- [ ] Add internal helpers for endpoint comparison and interval equality.
- [ ] Add safe forward maps for increasing and decreasing unary functions.
- [ ] Add safe backward maps for the same functions.
- [ ] Keep rational endpoints for asserted intervals.
- [ ] Decide how derived symbolic endpoints such as `ln(2)` are represented.

The last point is important: current asserted intervals require rational
literal endpoints, while propagation naturally derives symbolic endpoints.
The implementation may need separate asserted and derived interval
representations, or a validated internal constructor for symbolic endpoints.

### Phase 2: Unary Propagation

- [ ] Traverse expression trees directly.
- [ ] Implement `exp`, `ln`, and `sqrt`.
- [ ] Apply function-domain constraints.
- [ ] Support forward image and backward preimage.
- [ ] Iterate until stable.
- [ ] Return contradiction explicitly.

Required examples:

```text
domain of sqrt(ln(x))             => x >= 1
range of sqrt(ln(x)), x in [1,e²] => [0,sqrt(2)]
ln(x) <= 0                        => 0 < x <= 1
exp(x) in [1,e]                   => x in [0,1]
```

### Phase 3: Arithmetic Propagation

- [ ] Addition and subtraction.
- [ ] Multiplication with sign-known intervals.
- [ ] Division with zero-excluding denominator intervals.
- [ ] Integer powers on monotonic or otherwise unambiguous domains.
- [ ] Affine multi-variable propagation.
- [ ] Reuse strict-sign inference from `InEquality`.

### Phase 4: Solver Integration

- [ ] Seed propagation from `InEquality.Assumptions`.
- [ ] Use derived intervals during inequality rearrangement.
- [ ] Return refined assumptions with solved inequalities.
- [ ] Allow propagation to establish function domains automatically.
- [ ] Share contradiction reporting with interval intersection.
- [ ] Repeat propagation and rearrangement until stable.

At this stage, a condition such as `sqrt(ln(x)) < 2` should be able to derive
the necessary domain of `x` and then assist solving.

### Phase 5: Restricted Branches

- [ ] Support `sin`, `cos`, and inverse trigonometric functions only when an input
  interval establishes a monotonic branch.
- [ ] Validate principal ranges accurately.
- [ ] Reject intervals spanning turning points.

### Phase 6: Interval Sets and Branching

- [ ] Add `InEquality.IntervalSet` as a solver-owned finite union of intervals.
- [ ] Normalize interval sets: sort, drop empty pieces, and merge compatible
  adjacent or overlapping pieces.
- [ ] Implement union, intersection, and complement.
- [ ] Represent nonzero constraints as a two-piece interval set.
- [ ] Split interval sets at zero for reciprocal and division rules.
- [ ] Classify interval sets by sign when possible.
- [ ] Support disjoint polynomial and reciprocal solutions.
- [ ] Represent conditional solver results and render expression-valued
  branches through the existing piecewise DSL when appropriate.
- [ ] Branch on unknown coefficient and denominator signs.
- [ ] Add periodic preimages only when their bounded search domain is known.

### Phase 7: Relational Constraints and Explanations

- [ ] Represent relations between expressions, not only independent intervals.
- [ ] Add transitivity and simple difference-bound deductions.
- [ ] Track the source and rule for each derived restriction.
- [ ] Produce a proof-like explanation of solved inequalities.
- [ ] Detect and report useful contradiction chains where practical.

## Testing Strategy

Keep tests as executable lab smoke tests until the API stabilizes.

Each transfer rule needs:

- a forward case,
- a backward case,
- open-boundary coverage,
- closed-boundary coverage,
- an unbounded case,
- a contradiction case,
- an unsupported-domain case, and
- a composition case.

Important regression cases include:

```text
sqrt(ln(x))
ln(sqrt(x))
exp(ln(x))
sqrt(x / y)
1 / x with x > 0
1 / x with x < 0
1 / x with an interval containing zero
log_a(x) for both allowed base ranges
```

Tests should compare intervals structurally, not through formatted strings.

## What to Keep from the Prototype

The original lab identified the essential ideas:

- functions have domains and ranges,
- composition must align an output range with the next input domain,
- information should flow forward and backward, and
- nested restrictions can tighten the original variable.

Those ideas should remain.

The following prototype details should be replaced:

- tuple intervals without boundary information,
- a parallel `Composer` expression tree,
- endpoint evaluation without monotonicity checks,
- general backward solving through `reArrangeEquation`,
- global treatment of `cos` and `arccos` as invertible, and
- a single forward/backward pass.

## First Concrete Deliverable

The smallest useful implementation is:

```text
propagate:
    assumptions
    -> expression
    -> optional required output interval
    -> refined interval state or contradiction
```

It should support only:

- variables and numeric literals,
- `exp`,
- `ln`,
- `sqrt`, and
- composition of those functions.

Success is not measured by the number of supported functions. It is measured
by whether every derived interval is trustworthy and can be consumed by the
existing inequality solver.
