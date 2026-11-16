# Control as Inference: Phase 3 Tutorial Outline

This outline is for the library-backed literate tutorial. The intended target is
a readable `.fsx` note where prose explains the ideas and Simple-Symbolics traces
the main algebra.

Working title:

> Control as Inference: Making Good Futures Likely

Target reader: a smart high schooler who is comfortable with algebra, sums, and
probabilities, but has not studied optimal control or graphical models.

## 0. Orientation

Goal:

- Explain regular stochastic control.
- Show the special KL-control restriction.
- Derive the inference form with Simple-Symbolics.
- Be honest about where the conversion does not apply.

Library role:

- Use code to construct equations, sums, products, expectations, and traces.
- Keep inference algorithms as conceptual background unless implemented later.

Visualization note:

- One small roadmap diagram: regular control -> KL-control restriction ->
  unnormalized path model -> normalized optimal path distribution -> marginals.

## 1. Regular Control First

Story:

- A system has states `x_t`, actions `u_t`, transition probabilities
  `p(x_{t+1} | x_t, u_t)`, and costs.
- The regular goal is to choose controls that minimize expected future cost.

Equations:

- Expected finite-horizon cost.
- Bellman cost-to-go:
  `J(x,t) = min_u sum_y p(y|x,u)(R(x,u,y,t) + J(y,t+1))`.

Library-backed pieces:

- Construct the expected-cost expression.
- Construct the Bellman equation as symbolic notation.
- Do not attempt to solve arbitrary Bellman equations.

Visualization note:

- Static state graph or grid world.
- Static backward-time Bellman diagram.

## 2. Free Dynamics

Story:

- Define `q(y | x)` as the system's baseline behavior.
- `q` is what happens before the controller bends the future.
- A full trajectory probability under `q` is a product of one-step transitions.

Equations:

- `tau = (x_1, ..., x_T)`.
- `q(tau | x_0) = product_t q(x_{t+1} | x_t)`.

Library-backed pieces:

- Use `Vars.tau` for the trajectory notation.
- Write `q(tau | x_0)` and the Markov product directly in the visible formula.
- Trace product notation for the Markov chain without introducing a one-use
  path-probability helper.

Visualization note:

- Static chain `x_0 -> x_1 -> ... -> x_T`.

## 3. The KL-Control Restriction

Story:

- This paper does not handle every possible action-cost setup.
- It handles the case where effort is the cost of changing transition
  probabilities away from `q`.
- State costs remain separate.

Core formula:

```math
\hat R(x^t,u^t,x^{t+1},t)
=
\log
\frac{p^t(x^{t+1}|x^t,u^t)}
     {q^t(x^{t+1}|x^t)}
+ R(x^t,t).
```

Plain intuition:

- Making a natural transition likely is cheap.
- Making a rare transition likely is expensive.
- Making an impossible transition happen is forbidden unless `q` is changed.
- State cost says which states are bad; KL cost says how hard the controller is
  pushing the dynamics.

Failure cases:

- Same controlled transition probabilities but different action prices.
- Action prices unrelated to probability distortion.
- Controlled dynamics assigns probability to transitions that `q` forbids.
- Unknown dynamics in a model-free setting.

Library-backed pieces:

- Define the one-step KL-style control cost.
- Define path-level `KL(p || q) + E_p[R]`.
- Keep this section explicit and slow; it prevents overclaiming.

Visualization note:

- Small paired bar chart: `q(y|x)` versus `p(y|x)` with rare transitions visibly
  more expensive to boost.

## 4. Combine Cost and Dynamics Into `psi`

Story:

- Low-cost futures should become more likely.
- `exp(-R(tau))` turns costs into weights.
- The free dynamics supplies the baseline path probability.

Equations:

```math
\psi(\tau|x_0)
=
q(\tau|x_0)\exp(-R(\tau)).
```

Library-backed pieces:

- Introduce `psi` as the paper's unnormalized desirability/posterior weight.
- Write the path cost directly as the visible state-cost sum unless it becomes a
  reusable paper object in the derivation.
- Trace the move from `KL(p || q) + E_p[R]` to
  `sum_tau p(tau) log(p(tau) / psi(tau))`.

Visualization note:

- Static three-panel diagram: baseline `q`, cost weights `exp(-R)`, product
  `psi`.

## 5. Normalize `psi` to Get the Optimal Path Distribution

Story:

- `psi` is not necessarily a probability distribution because it may not sum to
  one.
- The normalizing constant is the partition function `Z`.
- The best controlled trajectory distribution is the normalized version of
  `psi`.

Equations:

```math
Z(x_0) = \sum_\tau \psi(\tau|x_0)
```

```math
p^*(\tau|x_0) = \frac{\psi(\tau|x_0)}{Z(x_0)}.
```

Library-backed pieces:

- Introduce `Z` as the paper's partition function.
- Write `p^*(tau | x_0) = psi(tau | x_0) / Z(x_0)` directly as the normalized
  posterior trajectory distribution.
- Trace Appendix A:
  - start from `C(p) = sum p log(p / psi)`;
  - add normalization constraint;
  - show `p = psi / Z`;
  - show optimal cost `C(p*) = -log Z`.

Implementation warning:

- The functional derivative step can be represented as a named step/helper.
  Do not claim the library has general variational calculus.

## 6. Why This Is Inference

Story:

- `q(tau)` is a prior over futures.
- `exp(-R(tau))` acts like evidence favoring good futures.
- `p*(tau)` is the posterior-like distribution after conditioning on "good
  future" evidence.

Equations:

- `p*(tau) proportional to q(tau) exp(-R(tau))`.

Library-backed pieces:

- Trace equivalence between the KL objective and normalization.
- Keep language careful: this is mathematically inference for this restricted
  class, not a metaphor for all control.

Visualization note:

- The same three-panel diagram can carry this section.

## 7. Recover the Next Control From a Marginal

Story:

- The agent does not need the whole future immediately.
- It needs the next controlled transition or action distribution.
- Get that by summing out the rest of the future.

Equations:

```math
p^*(x_1|x_0)
=
\sum_{x_2,\ldots,x_T} p^*(x_{1:T}|x_0).
```

Library-backed pieces:

- Write the marginalization formula directly.
- Trace the marginalization notation.

Visualization note:

- Highlight `x_1` in the trajectory chain and fade out the summed future.

## 8. Backward Messages

Story:

- Since the trajectory model is a chain, the marginal can be computed backward.
- This mirrors the Bellman backward recursion, but in probability-message form.

Equations:

```math
\beta^T(x^T) = 1
```

```math
\beta^t(x^t)
=
\sum_{x^{t+1}}
\psi_t(x^t,x^{t+1})\beta^{t+1}(x^{t+1})
```

```math
p^*(x^{t+1}|x^t)
\propto
\psi_t(x^t,x^{t+1})\beta^{t+1}(x^{t+1}).
```

Library-backed pieces:

- Define beta-message equations symbolically.
- Maybe trace one finite `T = 2` or `T = 3` symbolic expansion.
- Do not implement a general message-passing engine in the first pass.

Visualization note:

- Static chain with arrows flowing backward.
- Optional tiny stepper: advance one beta update at a time.

## 9. Graphical Structure and Why the Paper Cares

Story:

- In high-dimensional systems, full tables are too large.
- If `q` factorizes and costs decompose into sparse factors, the problem becomes
  a graphical model.
- Existing inference algorithms can exploit that structure.

Paper examples:

- Blocks world: planning as inference over allowed moves.
- Stag hunt: multi-agent cooperation where rewards couple agents.

Library-backed pieces:

- Express factorization notation:
  `q(x^{t+1}|x^t) = product_i q_i(x_i^{t+1}|x_i^t)`.
- Express sparse state cost:
  `R(x,t) = sum_alpha R_alpha(x_alpha,t)`.
- Do not reproduce full experiments.

Visualization note:

- Static factor graph sketch only if useful.

## 10. Continuous Gaussian / Path-Integral Bridge

Story:

- The paper also connects this to path-integral control for Gaussian noise.
- In that case, KL deviation between controlled and uncontrolled Gaussian
  dynamics becomes a quadratic control cost.

Core intuition:

- Shifting the mean of a Gaussian by control `u` has a KL cost proportional to
  `u^T nu^{-1} u`.

Library-backed pieces:

- Use Normal distribution, vectors/matrices, transpose/inverse, and integrals
  for a conceptual symbolic sketch.
- Do not claim full stochastic calculus automation.

Visualization note:

- Optional simple Gaussian curve showing a shifted mean; likely static.

## 11. Summary and Boundaries

Must say:

- Regular control chooses actions to minimize expected cost.
- KL control chooses a controlled future distribution.
- The conversion works when action effort is KL deviation from free dynamics and
  the remaining cost is state-only.
- The optimal distribution is normalized `q(tau) exp(-R(tau))`.
- Immediate control comes from marginals.
- Graphical-model inference matters because it can compute those marginals
  efficiently when structure exists.

Must not imply:

- every control problem is inference;
- the library solves arbitrary control problems;
- the library implements BP/JT/CVM;
- the continuous path-integral result is fully automated.

## Initial Implementation Checklist

1. Create `Simple-Symbolics/Lab/control-as-inference.fsx`.
2. Set up imports and formatting following `Lab/infinitude-of-primes.fsx`.
3. Use direct symbolic notation in the visible derivation. Do not create
   one-use helper names for path probabilities, costs, or Bellman terms. Visible
   `let` bindings are allowed only for real notation the reader should learn
   (`xu`, `Vars.tau`, later `psi`, `Z`, `beta`).
4. Build checked traces for:
   - `KL(p || q) + E_p[R]`;
   - rewrite to `sum p log(p / psi)`;
   - normalization `p* = psi / Z`;
   - optimal cost `-log Z`;
   - marginalization for `p*(x_1|x_0)`;
   - beta-message recurrence.
5. Render with the literate documenter.
6. Add only the most useful visuals after the algebraic skeleton works.
