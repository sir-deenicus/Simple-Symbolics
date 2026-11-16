# Control as Inference: Library Coverage Audit

This is phase 2 of the tutorial plan for Kappen, Gomez, and Opper's
"Optimal control as a graphical model inference problem."

Phase 1 explained the idea in normal prose. This note asks a narrower question:

> Does Simple-Symbolics have enough machinery to turn the derivations into a
> literate, checked tutorial?

Short answer: **yes for the paper's core derivation, with a few small
tutorial-local helpers.** The library can represent and trace the symbolic
steps that turn KL control into inference. It should not be presented as a full
graphical-model inference engine: junction trees, belief propagation, CVM, and
large numerical experiments are outside the current library surface.

## What the Paper Requires

The paper's mathematical spine is:

1. Start from ordinary stochastic control:
   `expected total cost under controlled dynamics`.
2. Restrict the control problem so the action-dependent cost is a KL distance
   from a free, uncontrolled dynamics `q`.
3. Combine the free dynamics and state costs into an unnormalized path weight
   `psi`.
4. Show that minimizing the KL objective gives
   `p*(trajectory | x0) = psi(trajectory | x0) / Z(x0)`.
5. Show that the optimal cost is `-log Z(x0)`.
6. Recover the immediate control from a marginal such as `p*(x1 | x0)`.
7. Compute that marginal by backward messages in the trajectory chain.
8. Explain when the graphical structure of `q` and `R` makes inference useful.
9. Explain the continuous Gaussian/path-integral special case at a high level.

The phase 3 tutorial does not need to reproduce the paper's full block-stacking
or stag-hunt experiments. It should cover them as examples of why approximate
inference matters, while keeping the checked derivation focused.

## Important Caveat

The paper is explicit that the conversion is not universal.

It applies to a restricted class of stochastic control problems where the
one-step cost can be written as

```math
\hat R(x^t,u^t,x^{t+1},t)
=
\log
\frac{p^t(x^{t+1}|x^t,u^t)}
     {q^t(x^{t+1}|x^t)}
+ R(x^t,t).
```

The first term is the cost of pushing the controlled transition `p` away from a
free transition `q`. The second term is an ordinary state cost. In this setup,
"control effort" is not an arbitrary price attached to an action. It is the
expected log-ratio between what the controller makes likely and what the free
dynamics would have made likely.

That is why the objective can be rewritten as

```math
\sum_{\tau} p(\tau)
\log \frac{p(\tau)}{q(\tau)}
+
\sum_{\tau} p(\tau) R(\tau)
=
\sum_{\tau} p(\tau)
\log
\frac{p(\tau)}
     {q(\tau)\exp(-R(\tau))}.
```

The denominator `q(tau) exp(-R(tau))` is an unnormalized probability model:
the free dynamics is the prior over trajectories, and `exp(-R)` is evidence
that favors low-cost trajectories. Normalizing that model gives the optimal
controlled path distribution.

The conversion can fail when a problem gives you:

- a controlled dynamics `p(x' | x,u)`;
- a separate action or transition cost `R(x,u,x',t)`;
- but no free dynamics `q(x' | x)` that makes the cost equal to the log-ratio
  above.

The intuition is simple: the inference trick only works when "effort" means
"how surprising the controlled transition is compared with natural behavior."
If an action has some externally assigned price that is not explainable as this
probability distortion, then the path-posterior story is no longer exact. The
problem may still be a perfectly good control problem; it just is not
automatically a KL-control inference problem.

A quick applicability test:

- If two actions lead to the same controlled transition probabilities but have
  different action prices, the KL form cannot express that difference.
- If an action is expensive for a reason unrelated to how it changes transition
  probabilities, the KL form may not fit.
- If the controller is allowed to put probability on transitions that the free
  dynamics says are impossible, the KL term becomes infinite unless `q` is
  changed to make those transitions possible.
- If all action dependence can be represented by changing `p(x'|x)` away from a
  fixed free dynamics `q(x'|x)`, and the remaining cost is state-only, the paper's
  conversion is in play.

There are three related warnings to preserve in phase 3:

- **Arbitrary action rewards are more general.** The paper compares with
  Toussaint and Storkey and notes that arbitrary `R(x,u)` is more general than
  the KL-control reward form.
- **The paper is model based.** It assumes the dynamics and costs are known.
  Model-free versions require sampling-based procedures.
- **Inference may still be hard.** Even when the conversion is valid, a factor
  graph can contain huge factors. The stag-hunt section needs auxiliary
  variables because the terminal reward factor is otherwise too large.

## Library Coverage

| Paper need | Simple-Symbolics support | Phase 3 decision |
| --- | --- | --- |
| Literate, checked derivation | `equationTrace`, `expressionTrace`, `Equation`, `<=>`, literate `.fsx` notes | Supported directly |
| Probability notation | `prob`, `probn`, `probc`, `probparam`, tupled variables | Supported directly |
| Sums and products over trajectories | `summation`, `products`, and the library's sigma/pi aliases | Supported directly |
| Expectations | `expectation`, `Summation.rewriteAsExpectation`, `rewriteExpectationAsSum` | Supported directly |
| KL / relative entropy notation | `Entropy.relativeEntropy`, entropy/cross-entropy helpers | Supported, but phase 3 should add a small finite-sum `klSum` helper for the paper's discrete trajectory derivation |
| Unnormalized `psi` | General expressions, `exp`, products, definitions | Supported as symbolic expressions; existing KL helper expects probability-like inputs, so use a tutorial helper |
| Partition function `Z` | Sums, definitions, equation traces | Supported; add a local `normalize`/`partition` helper for readability |
| `p* = psi / Z` derivation | Algebra, definitions, traces | Supported |
| Appendix A minimization with a normalization constraint | `D`, simplification, equation traces | Partially supported; the functional derivative step should be represented as a named checked step/helper, not sold as automatic variational calculus |
| Marginalization `p(x1|x0) = sum p(x1:T|x0)` | summation notation, probability notation, replacement helpers | Supported |
| Backward message recursion | Sums, equations, definitions | Expressible; the library will show the recurrence, not provide a general inference runtime |
| Bellman equation bridge | Equations, sums, `min` can be held symbolically if needed | Supported as notation/explanation; not an optimizer over policies |
| Continuous Gaussian/path-integral special case | Normal distribution, integrals, vectors/matrices, transpose/inverse | Partially supported; suitable for a conceptual symbolic sketch, not full stochastic-calculus automation |
| Junction tree, BP, CVM, MCMC | No current implementation found | Out of scope for the first literate tutorial; mention as paper algorithms |

## What Phase 3 Can Safely Claim

The library-backed tutorial can safely claim:

- It checks the algebraic re-expression of the KL-control objective.
- It shows the normalization trick that turns `psi` into `p*`.
- It traces why the optimum has cost `-log Z`.
- It represents the marginal and backward-message equations symbolically.
- It clarifies the relation between regular Bellman control and the inference
  view.
- It states the exact condition under which the conversion applies.

It should not claim:

- automatic solution of arbitrary stochastic control problems;
- automatic discovery of the required free dynamics `q`;
- implementation of junction tree, BP, CVM, or MCMC;
- full automated derivation of the continuous-time path-integral limit.

## Suggested Phase 3 Shape

Use a literate script, probably:

```text
Simple-Symbolics/Lab/control-as-inference.fsx
```

Do not build a tutorial-local helper layer just to make the F# shorter. In this
project, the code is the mathematical exposition. A visible `let` should mean
"this is notation the reader should remember," not "this was convenient while
programming."

Keep visible names only for genuine notation or reusable mathematical objects:

- `xu` for the state-action pair, because it is a deliberate notation choice;
- `Vars.tau` for the future trajectory, because it belongs with the existing
  Greek-letter variable vocabulary;
- later, possibly `psi`, `Z`, and `beta` when they are introduced as paper
  objects.

Write one-use formulas directly where they are displayed:

- use `probcn "p" x[t + 1Q] xu[t]`, not `pStep ...`;
- use `probcn "q" Vars.tau x0`, not `qPath ...`;
- use explicit sums/products for trajectory costs and path probabilities, not
  `pathCost`, `pathProbP`, or `pathProbQ`;
- use direct indexing such as `x[t]`, `u[t]`, and
  `R[[ x[t]; u[t]; y[i]; t ]]`, not wrapper functions like `RStep`.

Hidden checks may introduce boring names to keep verification readable, because
they are not part of the lesson. Visible exposition should stay mathematical.
If a helper starts to look generally useful after the tutorial is written, then
promote it to the library with the same care as `Vars.tau`.

## Minimal Visual Support

The phase 1 notes already identify the right visuals. For phase 3, keep them
restrained:

- a static chain diagram for `x0 -> x1 -> ... -> xT`;
- a static or lightly animated backward-message diagram;
- one small interactive distribution widget only if it makes the `q`, cost,
  `psi`, `p*` relationship clearer.

No broad simulator is needed for the first version.

## Verdict

Phase 3 is feasible if scoped to the paper's core argument:

> KL-control problems are exactly inference problems when control effort is the
> KL deviation from free dynamics plus state cost.

Simple-Symbolics has enough symbolic and literate-documentation support for
that argument. The main work is careful helper design and honest boundary
setting.
