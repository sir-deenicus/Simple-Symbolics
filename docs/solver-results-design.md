# Scalar equation solver results

## Proposed contract

A caller solving for a symbol needs to know which values satisfy the equation, under which assumptions, and which parts the solver could not decide. For example, solving a factored polynomial can yield a root at zero and a remaining quintic. Returning only zero loses the quintic. Returning the quintic equation among the roots makes its right side look like another root.

The checked entry point takes a target symbol, an equation, and a scalar domain (real or complex). The domain applies to the scalar unknowns and parameters. Explicitly approximate inputs and formulas retain their precision. The result describes the union of guarded branches. Each branch carries a conjunction of existing symbolic predicate expressions and one of four outcomes.

| Outcome | Meaning under the guard |
| --- | --- |
| Exact root value | The target equals this value. The value is defined and free of the target. |
| Approximate candidate value | A numerical formula produced this estimate. The branch makes no certification claim. |
| All values | Every target value in the stated domain satisfies the equation under the guard. |
| Unresolved equation and reason | The remaining solutions on this branch must still satisfy this equation. The reason identifies the unsupported operation or inconclusive step. |

An empty union means the equation has no solutions in the stated domain. It requires a proof, such as an exact nonzero constant equated to zero. Exact roots alone describe a complete finite solution only after every branch is accounted for. The caller can distinguish partial results by pattern matching on the branches. An invalid target or explicitly undefined input is an input error, distinct from a legitimate equation the solver cannot solve.

## Producing branches

1. Check the original equation and target before simplifying. Keep the original equation available as the residual whenever a proposed rewrite loses domain information. An identity gives all values only where both sides are defined. Carry known input restrictions through cancellation. When definedness cannot be established or represented for a transformation, retain the equation.
2. Apply each rearrangement with its mathematical preconditions. Equality with the requested symbol on the left and a target-free expression on the right is necessary to emit an isolated root. The steps used to reach the equality must also preserve equivalence in the selected domain. Unsupported nodes return the equation at the last equivalent step and a diagnostic naming the node. The trace contains only steps actually performed. Use the same step implementation for trace and ordinary solving.
3. A symbolic division requires a nonzero divisor. For example, over the reals, solving `a*x = b` gives `x = b/a` when `a <> 0` and all values when `a = 0` and `b = 0`. The remaining case has no solutions. A guard on a root alone cannot account for the zero-divisor case. When the existing solver cannot decide the complementary branch, retain the original equation under that complementary guard. Stop at the first undecided split to avoid recursively multiplying cases.
4. Real inverse rules carry their domains and account for every preimage. Solving `exp(x) = b` requires `b > 0` for the logarithm. A real absolute value can have two preimages. A principal trigonometric inverse alone cannot represent a periodic family. Complex exponentials have different preimages. A rule without complete branch accounting returns a residual in that domain. The separate exponential/logarithmic solver task can add collection and inversion rules to this contract.
5. Keep polynomial factorization in `rationalLinearFactors`. Preserve each extracted root and classify the remainder separately. Discard a constant remainder only when it is provably nonzero. A symbolic leading coefficient requires degree-drop accounting before using formulas that divide by it. If guards would be lost inside a helper, retain the polynomial before invoking that helper. Empty formula output, undefined expressions and nonfinite estimates cannot establish an empty solution set. A finite numerical estimate is a candidate. In the real domain an uncertain near-real root leaves an unresolved polynomial for certification. Incomplete numerical coverage also retains the residual. Exact factor and formula results preserve the existing traversal order and multiplicity where the existing API exposes them.

MathNet.Symbolic.Ext already supplies polynomial operations and structural occurrence checks. Simple-Symbolics supplies symbolic predicates in `Utils.fs`, including equality, inequality and ordered comparison. A list of guarded alternatives can represent both exact and unresolved results from one factorization. FSharp.Core's `Result` suits an invalid input, but a single success or error cannot express that mixed result. The interval propagation plan can reuse the guards when interval sets become available. The scalar fix needs no search engine.

## Public calls and consumers

The public typed entry points share one solver. Existing `solveFor` and `solveForWithTrace` retain their F# signatures and default to the complex domain. A complete, finite union of unconditional exact roots and approximate candidates projects to an equation list in solver order. Each estimate retains its `Approximation` nodes, including those within complex values. A proved contradiction projects to an empty list. A guard, an all-values branch or a residual requires a diagnostic naming the checked API. In particular, a known root followed by an unresolved quintic cannot be projected by dropping the quintic. The traced call applies the same projection and returns the steps used.

The compiled calculator spelling is `solve for real x in exp(x) = 5`. The optional word `real` qualifies the following target. In `solve for real in real + 1 = 4`, the target is the variable named `real`. Both existing forms, `solve for x in ...` and `solveFor x ...`, keep the complex default. A complex-domain residual for an exponential equation names the missing periodic family and gives the corresponding real command. For this example the real result is `x = ln(5)`. Unqualified `solve for x in x^2 + 1 = 0` retains both complex roots. The solve expression carries the selected domain through substitution, dependency tracking and evaluation.

### Caller inventory

| Source and call | Result at the call site |
| --- | --- |
| `Solving.fs`, `solveFor` calls `solveForWithTrace` | Both wrappers use the same projection. An unconditional numeric quartic can still yield approximate equations. Partial factorization yields a diagnostic. |
| `mathlang-parsers/Eval.fs`, the `SolveFor` evaluator | Consume the typed branches. Display estimates as estimates, each guard beside its result, identities and contradictions in words, and residuals with reasons. An invalid request uses the evaluation-error path. |
| `mathlang-parsers/calc.fsx`, standalone `SolveFor` evaluator | With the updated library the existing call receives the equation-list projection or its diagnostic. With a pinned older library it retains that package's behavior. The qualifier belongs to the compiled parser pending separate standalone synchronization. |
| `Lab/propagatingOnIntervals.fsx`, `Composer.Align` | Both endpoint calls in the variable case and both in the composed case currently take `.Right`. Use real-domain results. Narrow the range only for justified, unique endpoints with the required monotonicity on the input interval. An inconclusive endpoint leaves that narrowing unresolved. |
| `on-math-amplifiers.fsx`, change-of-base example | The trace applies `reArrangeEquation z`. Isolating `z` by division needs a nonzero logarithmic coefficient. Without the base assumptions the equation-only call gives a diagnostic. The checked form exposes the condition. |
| `Derivations.fs`, `deriveTrivialEqualities` | Physical formula rearrangements assume nonzero divisors. Each input equality is retained. A unique exact root under these assumptions supplies the inferred equality. |
| `Solving.fs`, `reArrangeEquation` and `invertFunction` | Both consume the internal rearranger. The former returns an unconditional isolated equation or a diagnostic. The latter returns a unique inverse and trace or a diagnostic, including when collecting terms makes no progress. |

The tracked source contains no additional direct caller of the public `invertFunction`. The obsolete Lab solver defines and calls its own functions of that name and of the name `reArrangeEquation`. The repository's MathNotes sources and tracked notebooks contain no direct calls to these four APIs. The dynamical-systems notebook examples in `KNOWN_ISSUES.md` used package 0.9.9. Upon upgrading, a client reading a root's right side can still do so for complete, unconditional finite results. It must use the typed API for conditional or partial results.

## Verification and delivery

First verify the typed result and the trace against the same inputs. A cubic with roots at zero and both signs must retain all three roots. A polynomial such as `x*(x^5+x+1) = 0` should retain zero and the unsupported remainder after rational extraction. An unavailable symbolic cubic formula must return a residual. A mismatched identifier on the left cannot establish a root for the target. The reported logarithm containing an absolute value must retain a meaningful equation and diagnostic at any unsupported step.

Exercise `a*x = b` at nonzero and zero coefficients, including the identity and contradiction cases. Run the qualified real exponential, the unqualified complex exponential with its real-command hint, and the unqualified complex quadratic through the calculator. Compare both legacy projections for a complete numeric quartic and for a partial polynomial result. The former retains its approximate values. The latter reports a diagnostic. A real-domain candidate whose reality is uncertain retains a residual.

Implement the typed producer and rearrangement first, migrate the consumers against that producer, then verify the calculator and shared library together. The dependent exponential solver, interval, quantity and certification tasks can adopt the accepted contract independently.
