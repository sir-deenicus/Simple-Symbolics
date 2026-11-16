# Control as Inference: A Plain-Language Explainer

This note is phase 1 of a longer tutorial plan for Kappen, Gomez, and Opper's
"Optimal control as a graphical model inference problem." The goal here is not
yet to use Simple-Symbolics for the derivations. The goal is to make the story
clear enough that a smart high schooler can follow the main idea:

> regular control asks "what should I do?"
>
> control as inference asks "which futures should become more likely?"

The later literate version should turn the displayed equations into checked
symbolic steps.

## 1. The Usual Control Problem

Imagine a small robot in a maze.

At each moment, the robot has:

- a **state**, such as "I am in square 7";
- an **action**, such as "move left" or "move right";
- a **transition rule**, which says where it might end up after the action;
- a **cost**, which says how bad that move or state is.

The robot wants to reach good states and avoid bad ones. If the maze has traps,
long routes, or random slips, the robot should choose actions that keep the
expected future cost small.

In symbols:

- `x_t` is the state at time `t`.
- `u_t` is the action or control at time `t`.
- `p(x_{t+1} | x_t, u_t)` is the probability of the next state.
- `R(x_t, u_t, x_{t+1}, t)` is the cost of taking that step.

If the robot starts at `x_0`, follows controls `u_0, ..., u_{T-1}`, and ends at
time `T`, its expected total cost is

```math
C(x_0, u_{0:T-1})
=
E\left[
  \sum_{t=0}^{T-1} R(x_t, u_t, x_{t+1}, t)
  + R(x_T, T)
\right].
```

That equation only says:

> average over all possible futures, add up the costs along each future, and
> choose controls that make that average small.

**Visualization note:** A simple SVG grid-world or state graph would help here.
Nodes are states, arrows are actions, and arrow labels are transition
probabilities/costs. No interactivity needed yet.

## 2. Bellman's Idea: Solve Backwards

The classic way to solve a control problem is dynamic programming.

The key trick is to ask:

> If I am in state `x` at time `t`, what is the best expected cost from here to
> the end?

Call that number the **value function** or **cost-to-go**:

```math
J(x,t).
```

At the final time, there are no more moves, so the value is just the final cost:

```math
J(x,T) = R(x,T).
```

One step earlier, the robot can try each action `u`, look at every possible next
state `y`, and add:

1. the immediate cost of moving from `x` to `y`;
2. the future cost of being at `y`.

That gives the Bellman equation:

```math
J(x,t)
=
\min_u
\sum_y
p(y | x,u)
\left(
  R(x,u,y,t) + J(y,t+1)
\right).
```

Read it slowly:

- `sum_y` means "consider every possible next state."
- `p(y | x,u)` weights each next state by how likely it is.
- `R(...) + J(...)` is "cost now plus best future cost."
- `min_u` chooses the action with the smallest expected result.

Bellman's equation is powerful because it turns a huge future planning problem
into many one-step problems solved backward from the end.

But it can be expensive. If there are many states, many time steps, or many
interacting parts, storing and computing `J(x,t)` everywhere can become too hard.

**Visualization note:** A small backward-time diagram would help. Show terminal
values at time `T`, then arrows flowing backward to compute `J(x,T-1)`,
`J(x,T-2)`, and so on. A tiny step-through button could be useful, but a static
SVG is enough for the first version.

## 3. A Different Question

Regular control says:

> Choose an action.

Control as inference says:

> Choose a probability distribution over futures.

That sounds strange, but it is a small shift.

Instead of asking "which command should I send?", imagine asking:

> What would the world look like if the good futures became much more likely,
> while still staying close to the system's natural behavior?

The word **inference** means "updating beliefs from evidence." For example, if
you see wet streets, you infer that rain became more likely.

Control as inference uses the same idea, but with goals:

> If a future has low cost, treat it like it has strong evidence in its favor.
> If a future has high cost, treat it like weak evidence.

So the agent does not directly command a future. It reshapes the probability of
futures.

## 4. Free Dynamics: What Happens Without Control

First define the system's uncontrolled behavior:

```math
q(y | x).
```

This is the **free dynamics**. It says:

> If I do nothing special from state `x`, how likely am I to end up in state
> `y`?

For a full trajectory

```math
\tau = (x_1, x_2, ..., x_T),
```

the free probability of the trajectory is

```math
q(\tau | x_0)
=
\prod_{t=0}^{T-1} q(x_{t+1} | x_t).
```

That is just the chain rule for a Markov process:

> the probability of a path is the product of the step-by-step probabilities.

**Visualization note:** A chain diagram is ideal here:
`x_0 -> x_1 -> x_2 -> ... -> x_T`, with each arrow labeled by `q(x_{t+1}|x_t)`.
This should be SVG, not interactive.

## 5. Control Costs as "Distance From Nature"

Now suppose a controller changes the transition rule from `q` to `p`.

If `p` is very different from `q`, the controller is forcing the system away from
what it naturally tends to do. That should cost something.

The paper measures that control cost using relative entropy, also called KL
divergence:

```math
KL(p || q)
=
\sum_{\tau}
p(\tau | x_0)
\log
\frac{p(\tau | x_0)}{q(\tau | x_0)}.
```

You do not need to know information theory to get the intuition:

> KL is a "surprise bill." It charges you when the controlled futures `p` make
> things happen that the free dynamics `q` thought were unlikely.

So the total objective becomes:

```math
C(p)
=
KL(p || q)
+
E_p
\left[
  \sum_{t=0}^{T} R(x_t,t)
\right].
```

This says:

> Find a controlled future distribution `p` that keeps state costs low, but does
> not drift too far from the natural dynamics `q`.

This is the bridge from ordinary control to inference. The controller no longer
chooses a single action sequence first. It chooses a better distribution over
future paths.

The important restriction is that the "effort" part of the cost has a very
specific meaning.

The paper is not saying:

> every action can have any price we feel like assigning to it.

It is saying:

> control effort is the price of making the next-state probabilities different
> from the free dynamics.

Suppose the free dynamics says that from state `x`, the next state `y` has
probability `q(y | x)`. A controller changes that to `p(y | x)`. The paper
charges the controller by the log-ratio

```math
\log \frac{p(y|x)}{q(y|x)}.
```

That charge has a concrete interpretation:

- making a naturally common transition common is cheap;
- making a naturally rare transition common is expensive;
- making an impossible transition happen is not allowed, because if
  `q(y | x) = 0` and `p(y | x) > 0`, the log-ratio blows up.

The state cost `R(x,t)` is separate. It says which states are good or bad. So
the paper's special form is:

```math
total cost
=
cost of distorting the dynamics
+
cost of visiting bad states.
```

That exact shape is what makes the inference trick work. The objective becomes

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

Now `q(tau) exp(-R(tau))` looks like an unnormalized probability model:

- `q(tau)` is the prior over futures;
- `exp(-R(tau))` is evidence favoring low-cost futures;
- normalizing their product gives the optimal controlled distribution.

If an action has an arbitrary price that cannot be expressed as this log-ratio
against one free dynamics `q`, then the algebra above breaks. The problem may
still be solvable by ordinary control methods, but it is not automatically an
inference problem in the paper's sense.

**Visualization note:** A paired bar chart would help: one distribution `q`
showing natural path probabilities, one distribution `p` showing controlled path
probabilities. A light interaction could let the reader increase a path cost and
watch that path's probability shrink. This is the most useful interactive idea
in the note; keep it small.

## 6. Turning Costs Into Probability Weights

A high cost should make a trajectory less likely. A low cost should make it more
likely.

A standard way to turn costs into weights is:

```math
\exp(-\text{cost}).
```

Why the minus sign?

- If cost is large, `exp(-cost)` is small.
- If cost is small, `exp(-cost)` is large.

For a trajectory `tau`, define an unnormalized weight:

```math
\psi(\tau | x_0)
=
q(\tau | x_0)
\exp
\left(
  -\sum_{t=0}^{T} R(x_t,t)
\right).
```

This is the heart of the idea.

It says:

> Start with the natural probability of a future. Then multiply by a reward-like
> factor that favors low-cost futures.

But `psi` is not yet a probability distribution, because its values may not add
up to 1. To fix that, divide by the total weight:

```math
Z(x_0)
=
\sum_{\tau}
\psi(\tau | x_0).
```

`Z` is called the **partition function** or normalizing constant.

The optimal controlled trajectory distribution is:

```math
p^*(\tau | x_0)
=
\frac{1}{Z(x_0)}
\psi(\tau | x_0).
```

Expanded:

```math
p^*(\tau | x_0)
=
\frac{
  q(\tau | x_0)
  \exp\left(-\sum_{t=0}^{T} R(x_t,t)\right)
}{
  \sum_{\tau'}
  q(\tau' | x_0)
  \exp\left(-\sum_{t=0}^{T} R(x'_t,t)\right)
}.
```

This looks like a probability update:

```text
new belief over futures
=
old dynamics
times
preference for low cost
then normalized.
```

That is why this is control **as inference**.

**Visualization note:** A three-panel SVG would be excellent:
free path probabilities `q`, cost weights `exp(-R)`, and normalized result
`p*`. This should stay static unless the earlier bar-chart interaction is not
used.

## 7. Why the Normalized Distribution Is Optimal

The paper's key mathematical result is:

> If the objective is KL distance from free dynamics plus expected state cost,
> then the best controlled distribution is exactly the normalized `psi` above.

The short reason is that the cost can be rewritten as:

```math
C(p)
=
\sum_{\tau}
p(\tau | x_0)
\log
\frac{p(\tau | x_0)}{\psi(\tau | x_0)}.
```

Since `psi` is not normalized, introduce `Z`:

```math
\psi(\tau | x_0)
=
Z(x_0) p^*(\tau | x_0).
```

Substitute that into the cost:

```math
C(p)
=
\sum_{\tau}
p(\tau | x_0)
\log
\frac{p(\tau | x_0)}{p^*(\tau | x_0)}
-
\log Z(x_0).
```

The first term is a KL divergence:

```math
KL(p || p^*).
```

KL divergence is always at least zero, and it is zero only when `p = p*`.

Therefore:

```math
C(p)
=
KL(p || p^*) - \log Z(x_0).
```

The smallest possible value happens when

```math
p = p^*.
```

The optimal cost is then:

```math
C(p^*) = -\log Z(x_0).
```

So the difficult control problem becomes:

> compute a normalizing constant and useful marginals of a probability model.

That is an inference problem.

## 8. From Full Futures to the Next Move

A full trajectory distribution tells us probabilities for entire futures:

```math
p^*(x_1, x_2, ..., x_T | x_0).
```

But at time `0`, the controller only needs to decide what happens next.

So it computes the marginal probability of the next state:

```math
p^*(x_1 | x_0)
=
\sum_{x_2, ..., x_T}
p^*(x_1, x_2, ..., x_T | x_0).
```

This is just "add up all futures that begin with the same next state."

For example:

- path A starts by going left;
- path B starts by going left;
- path C starts by going right.

To know how likely "left" is, add the probabilities of A and B.

This is where graphical model inference enters. The trajectory is a chain, and
chains can be handled by message passing.

## 9. Backward Messages

Define a local pairwise weight:

```math
\psi_t(x_t, x_{t+1})
=
q(x_{t+1} | x_t)
\exp(-R(x_{t+1}, t+1)).
```

This weight combines:

- the natural chance of moving from `x_t` to `x_{t+1}`;
- the desirability of the next state.

Now define a backward message:

```math
\beta_T(x_T) = 1.
```

Then move backward:

```math
\beta_t(x_t)
=
\sum_{x_{t+1}}
\psi_t(x_t, x_{t+1})
\beta_{t+1}(x_{t+1}).
```

Read this as:

> The goodness of being at `x_t` is the sum over next states of:
> chance of going there, times desirability of going there, times future goodness.

Finally, the probability of the next state is proportional to:

```math
p^*(x_1 | x_0)
\propto
\psi_0(x_0, x_1)\beta_1(x_1).
```

That is the same kind of computation used in graphical models.

**Visualization note:** A chain with messages moving backward is very helpful.
Use an SVG with arrows from `x_T` back to `x_0`. If interactivity is used, make
it a single "next message" stepper, not a full simulator.

## 10. What Happened to Actions?

This is the question everyone should ask.

Regular control talks about actions `u`. Control as inference talks about a
controlled distribution `p*`.

So where did the action go?

For this class of problems, an action can be understood as something that changes
the next-state distribution. Instead of saying

```text
choose u, which creates p(y | x,u),
```

we solve directly for the best next-state distribution:

```text
choose p*(y | x).
```

If the real system needs a physical command, there are two common next steps:

1. choose the command whose transition distribution best matches `p*(y | x)`;
2. sample or plan according to `p*(y | x)` when the "action" is itself a choice
   among next states.

So actions are not magic-ed away. The inference view changes the intermediate
object we compute.

## 11. Why This Is Useful

The usual Bellman approach solves for a value function over states.

The inference approach solves for probabilities and marginals in a graphical
model.

That matters because graphical models have a large toolbox:

- exact message passing on chains and trees;
- approximate message passing on loopy graphs;
- variational approximations;
- sampling methods;
- ways to exploit sparse structure.

This is the paper's practical promise:

> If a control problem has graphical structure, use inference algorithms that
> already know how to exploit graphical structure.

## 12. The Bridge in One Page

Regular control:

```math
J(x,t)
=
\min_u
\sum_y
p(y | x,u)
\left(
  R(x,u,y,t) + J(y,t+1)
\right).
```

Control as inference:

```math
p^*(\tau | x_0)
=
\frac{
  q(\tau | x_0)
  \exp(-\text{trajectory cost})
}{
  \sum_{\tau'}
  q(\tau' | x_0)
  \exp(-\text{trajectory cost of }\tau')
}.
```

Bridge:

```math
\text{control effort}
=
KL(p || q),
```

so the best controlled dynamics should:

- prefer low-cost states;
- remain close to free dynamics;
- be computable as an inference distribution.

In plain English:

> Bellman control chooses the best action by looking backward through future
> costs. Control as inference makes good futures probable, then uses probability
> machinery to find what should happen next.

## 13. Suggested Visuals for the Finished Tutorial

Keep the visual layer modest. The math should carry the tutorial.

1. **Regular control state graph**
   - SVG.
   - Shows states, actions, transition probabilities, and costs.
   - Place near section 1.

2. **Backward Bellman recursion**
   - SVG or very small stepper.
   - Shows values being computed from the final time backward.
   - Place near section 2.

3. **Cost reshapes probability**
   - Best candidate for light interactivity.
   - Sliders for two or three path costs; bars show `q`, `exp(-cost)`, and `p*`.
   - Place near sections 5-6.

4. **Trajectory chain and backward messages**
   - SVG.
   - Shows `x_0 -> x_1 -> ... -> x_T`, then backward beta messages.
   - Place near sections 8-9.

Avoid turning this into a game or dashboard. One tiny interactive probability
reshaping demo is enough.

## 14. What the Library-Backed Version Should Prove

The later Simple-Symbolics literate tutorial should make these steps executable:

1. Bellman recursion as a traced equation.
2. Expansion of `KL(p || q) + E_p[R]`.
3. Rewriting the objective as `sum p log(p / psi)`.
4. Introducing `Z` and `p* = psi / Z`.
5. Showing `C(p) = KL(p || p*) - log Z`.
6. Concluding the minimum occurs at `p = p*`.
7. Marginalizing `p*(x_1, ..., x_T | x_0)` to `p*(x_1 | x_0)`.
8. Deriving the backward message recursion.

That is the core of the paper in tutorial form.
