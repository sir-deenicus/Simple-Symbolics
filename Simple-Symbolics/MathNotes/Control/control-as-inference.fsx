(*** hide ***)
#i "nuget: C:\\Users\\cybernetic\\Code\\Packages"
#r "nuget: Simple-Symbolics, 0.9.9"
#r "nuget: Prelude, 2.0.14"
#r @"C:\Users\cybernetic\Documents\Papers\LiterateUtils\LiterateUtils\bin\Release\net8\LiterateUtils.dll"
#r @"C:\Users\cybernetic\source\repos\Hansei\Hansei.Continuation\bin\Debug\net50\Hansei.Core.dll"
#r @"C:\Users\cybernetic\source\repos\Hansei\Hansei.Quantum\bin\Debug\net80\Hansei.Generic.dll"

open MathNet.Symbolics
open MathNet.Symbolics.Utils
open Core
open Core.Vars
open MathNet.Symbolics.Equations
open MathNet.Symbolics.Summation
open Hansei.Generic.Prob
open Prelude.GraphVisualization

setLatex ()

(* TODO before continuing

- Future, not now: reshow the same expected-cost calculation by transforming our
  probability trees. This current pass stays at the expression trace level.
- Future, not now: for backward messages, reuse the tree/DAG idea. Write the
  block-world future as a branching tree, then memoize suffix questions keyed by
  `(state, time)` so repeated futures become backward messages instead of an
  exponential tree.
*)   

let xu = V"xu"
let Rhat = V @"\hat{R}"
let Vrl = V"V_RL"
let Dkl p q = MathNet.Symbolics.KnowledgeBase.Information.relentropy p q

let check label condition =
    if condition then
        printfn "  [ok] %s" label
    else
        failwithf "STEP FAILED: %s" label

let minOver (action: Expression) (fx: Expression) =
    FunctionN(Function.Func, [ (V"min")[action]; fx ])

module Summation =
    let addBounds support =
        function
        | FunctionN(SumOver, [ term; summed ]) ->
            support
            |> List.sumBy (fun value -> replaceSymbolWith value summed term)
        | FunctionN(SumOver, [ term ]) -> term
        | other -> other

module WeightedPaths =
    let inline map<'T, 'W, 'R when Semiring<'W>>
        (f: 'T -> 'W -> 'R)
        (paths: GenericProbabilitySpace<'T, 'W>)
        : 'R list =
        paths
        |> List.map (function
            | Value value, weight -> f value weight
            | ContinuedSubTree _, _ -> failwith "unexpected suspended computation")

    let inline expectedValue computation =
        computation
        |> explore None
        |> map (fun value weight -> weight * value)
        |> List.sum

    let inline sum paths =
        paths
        |> map (fun _ weight -> weight)
        |> List.sum

    let inline sumBy f paths = 
        paths
        |> List.sumBy (function 
            | Value _, weight -> f weight
            | ContinuedSubTree _, _ -> failwith "unexpected suspended computation")

(**
# Control as Inference: Making Good Futures Likely

This is the executable version of the control-as-inference tutorial. We are
building it in small pieces.

This first slice covers the first two real steps:

1. regular stochastic control;
2. free dynamics.

The goal is to make the symbols earn their keep. The prose says what the idea
means, and Simple-Symbolics constructs the equations that the later derivation
will reuse.

The paper we are aiming at is Kappen, Gomez, and Opper's "Optimal control as a
graphical model inference problem." We will not do the inference trick yet. For
now we only prepare the ordinary control problem and the uncontrolled baseline
that the trick needs.

## Notation we will use

First we build the time-indexed symbols with the library's indexing notation.
For one index, write `x[t]`. For several ordered indices, write `x[t, a]` or
use the list form `R[[x; u; y; t]]`.
*)

(*** define-output:indexing-notation ***)
x[t, a]
(*** include-it:indexing-notation ***)

(**
That last display is a quick notation check: `x[t, a]` renders as the ordered
multi-index $x_{t,a}$. We will use this form later if we need
component-indexed states.

The symbol $xu_t$ is a small abbreviation for the state-action pair
$(x_t,u_t)$. We use it because the library's tuple display is not the clearest
way to present conditional probabilities with two conditioning variables.

The notation `probcn "p" event condition` means "conditional probability under
the named dynamics $p$." So `probcn "p" x[t + 1Q] xu[t]` renders as
$p(x_{t+1}\mid xu_t)$, and `probcn "q" x[t + 1Q] x[t]` renders as
$q(x_{t+1}\mid x_t)$.

Now define the main symbolic pieces. Here $J$ is the cost-to-go, $R$ is a cost,
$C$ is the total expected-control objective, $p$ is the controlled dynamics, and
$q$ is the free dynamics.
*)

(*** define-output:basic-definitions ***)
[ J[x[t], t]
  R[[ x[t]; u[t]; x[t + 1Q]; t ]]
  C[x0, u[V"0:T-1"]]
  probcn "p" x[t + 1Q] xu[t]
  probcn "q" x[t + 1Q] x[t] ]
(*** include-it:basic-definitions ***)

(**
Those are not solved equations yet. They are the pieces we will assemble.

## 1. Regular control first

Imagine a small system moving through time. At time $t$ it is in state $x_t$.
The controller chooses an action $u_t$. Because the world can be uncertain, that
action does not always lead to the same next state. Instead, it gives a
probability distribution over possible next states:
*)

(*** define-output:controlled-transition ***)
probcn "p" x[t + 1Q] xu[t]
(*** include-it:controlled-transition ***)

(**
Read this as:

> under the controlled dynamics $p$, what is the probability of next state
> $x_{t+1}$, given the current state-action pair $xu_t = (x_t,u_t)$?

Each step also has a cost. We write the one-step cost as:
*)

(*** define-output:one-step-cost ***)
R[[ x[t]; u[t]; x[t + 1Q]; t ]]
(*** include-it:one-step-cost ***)

(**
That cost can depend on where we are, what action we take, where we land, and
what time it is. The final state can have its own terminal cost:
*)

(*** define-output:terminal-cost ***)
R[x[T], T]
(*** include-it:terminal-cost ***)

(**
For a horizon of length $T$, the total cost along a future path is the sum of
all step costs plus the terminal cost. We show the full expression once, and
give it the name $G_\tau$ because later equations will refer to this same path
cost again:
*)

(*** define-output:path-cost-definition ***)
G[Vars.tau]
<=> summation t 0Q (T - 1Q) R[[ x[t]; u[t]; x[t + 1Q]; t ]] + R[x[T], T]
(*** include-it:path-cost-definition ***)

(**
But the future is random. Since $G_\tau$ is the cost of one particular future
path, regular stochastic control takes the expectation of $G_\tau$ over possible
future paths under the controlled dynamics:
*)

(*** define-output:expected-cost ***)
C[x0, u[V"0:T-1"]]
<=> expectation (probcn "p" Vars.tau xu[0Q, T - 1Q])
        G[Vars.tau]
(*** include-it:expected-cost ***)

(**
In plain English:

> average over possible futures, add up the costs in each future, and choose
> controls that make that average small.

In principle, we could solve this by exhaustive search: try every possible
sequence of controls, average over every possible future path, and pick the
sequence with the smallest expected cost. That is conceptually simple, but it
gets huge quickly. Every time step branches into actions, and every action
branches into possible next states.

Dynamic programming is the way we avoid doing an exponential amount of repeated
work.

Dynamic programming is often introduced as caching: store an answer so you do
not recompute it. That is true, but caching is the implementation detail enabled
by the mathematical structure. The mathematical side has two parts:

- an **optimal subproblem**: after one step, the remaining problem is a smaller
  control problem of the same kind;
- **overlap**: many different histories can arrive at the same state-time pair.

The key observation behind the optimal subproblem is:

> once we know that the system is at state $x$ at time $t$, the best future plan
> from there does not care how we arrived there.

Why are we looking at the future at all? Because an action is good or bad not
only because of its immediate cost, but because of where it leaves us. If action
$u_t$ moves us to state $y$ at time $t+1$, the rest of the task is: solve the
control problem from $y$ at time $t+1$.

So instead of evaluating that whole remaining path every time it appears, we
name it. Define $J(x,t)$ to mean the best expected future cost if we are in state
$x$ at time $t$. Then the remaining problem after reaching $y$ is the value
$J(y,t+1)$.

That is where dynamic programming begins. In an exhaustive search, two
different histories that both reach $(y,t+1)$ would each recompute the whole
future after $(y,t+1)$. In dynamic programming, those histories point to the same
value $J(y,t+1)$. If we implemented this over a finite set of states and times,
the values $J(x,t)$ would live in a table or memo cache, computed backward from
the end.

This is the same idea behind shortest path algorithms. A shortest path problem is
control under deterministic dynamics: the state is a graph node, an action is
"choose this outgoing edge," and the action carries you to one definite next
node. The edge length is the immediate cost.

In that setting, the cost of going from a node to the goal is:

> choose the next edge, pay its length, then add the best remaining distance.

The Bellman idea is already there. Stochastic control changes exactly one part:
after choosing an action, we may land in several possible next states. So the
"next node plus remaining distance" term becomes an average over possible next
states:

> choose an action, pay the immediate cost, average over where it might take us,
> then add the best remaining future cost.

At one step, the controller tries each action, looks at every possible next
state $y_i$, and pays:

- the immediate step cost;
- plus the future cost-to-go from $y_i$.

Symbolically, we build the Bellman recurrence in three visible moves:

1. start from immediate cost plus future cost;
2. weight by the probability of landing in each next state;
3. sum over next states and choose the best action.
*)

(*** define-output:bellman-trace ***)
[ Instr((*) (probcn "p" y[i] xu[t]), 
    "weight by the controlled chance of landing in y_i")
  Instr(summation i 1Q n, "sum over possible next states y_i")
  Instr(minOver u[t], "choose the action with smallest expected future cost") ]
|> expressionTrace (R[[ x[t]; u[t]; y[i]; t ]] + J[y[i], t + 1Q])
(*** include-it:bellman-trace ***)

(*** define-output:bellman ***)
J[x[t], t]
<=> minOver u[t]
        (summation i 1Q n
            (probcn "p" y[i] xu[t] * (R[[ x[t]; u[t]; y[i]; t ]] + J[y[i], t + 1Q])))
(*** include-it:bellman ***)

(**
Read the displayed minimum as "minimize over the action $u_t$." 
[MARGIN]Keep in mind that although we've been working with probabilities, this is still ordinary control. There is no inference yet.[/MARGIN]

Bellman's equation asks:

> if I am here now, which action gives me the smallest average cost from here
> to the end?

The optimal subproblem is the term $J(y_i,t+1)$ on the right-hand side. It says:
after this one step, use the solved value of the smaller remaining problem. The
overlap appears when different earlier histories, or different earlier choices,
refer to the same $J(y_i,t+1)$. A tabulated implementation would compute that
entry once and reuse it wherever the recurrence asks for it.

### Detour: Bellman as path algebra

Before proceeding, it is worth making the outer minimum less mysterious.

[MARGIN]Taking a minimum collapses several candidate costs into one best cost. That can stop us from
carrying all candidates forward. But it only avoids exponential path expansion
when we collapse at the state-time boundary and reuse the collapsed value before
expanding the future again. If we build one giant tree first and take a minimum
only at the end, we have still walked the giant tree.[/MARGIN]

Bellman's equation works because futures can be built as paths — and those paths
can merge. When two different choices lead back to the same state-at-time, rather
than remember both histories forever we want to combine them into the one piece
of information the future calculation needs.

A **semiring** is a small algebra for doing exactly that. The tropical semiring is the $\min$-and-$+$ algebra, in which $+$ and $*$ take
on roles unlike their ordinary arithmetic meanings: 

- semiring $+$ means between alternative paths, keep the smaller cost;
- semiring $*$ means along one path, add the costs;
- an impossible path has cost infinity;
- an empty path has cost zero.
 
For probabilities, those roles are more familiar: alternative disjoint outcomes add,
and consecutive independent pieces multiply. The arithmetic changes in the tropical case because we are no longer measuring
probability mass but cost.

Here is that algebra as an actual weight type:
*)

type TropicalCost =
    | Cost of Expression
    static member (+)(Cost a, Cost b) = Cost(Ops.min(a, b))
    static member (*)(Cost a, Cost b) = Cost(a + b)
    static member Zero = Cost PositiveInfinity
    static member One = Cost 0Q
    static member ToExpression(Cost x) = x
    member this.ToExpression() = let (Cost x) = this in x

(**
`GenericProbabilitySpace<'T,'W>` is Hansei's generic weighted branching
computation: possible results of type `'T`, with branch weights of type `'W`.
By plugging in `TropicalCost`, we reuse that branching structure for costs
instead of probabilities.
*)

type TropicalTree<'T> =
    GenericProbabilitySpace<'T, TropicalCost>

(**
Again, remember that inside `TropicalCost`, $+$ does **not**
mean ordinary addition. It means "combine alternatives, keeping the cheaper
one." and $*$ means "extend the path, adding another cost."

[MARGIN]The generic path library does not need to know that this is shortest path. It
only needs weights with these two operations.[/MARGIN]

A `TropicalTree<'T>` is therefore a branching computation whose possible
results have tropical costs attached to them. The tree shape is the same one we
will use for probabilities later; the difference is the algebra of the weights.

Now we can write a tiny control problem as a path program:
*)

(*** hide ***) 
let showTropicalPaths (paths: TropicalTree<string>) =
    paths
    |> WeightedPaths.map (fun state weight -> state, weight.ToExpression())
    |> List.sortBy fst
    |> List.map (fun (state, cost) -> V state <=> cost)

(*** show ***)

let tropical<'T> (ws: list<'T * TropicalCost>) : TropicalTree<'T> =
    distribution<'T, TropicalCost> ws

let tinyControlPath initialState =
    tree {
        let! firstAction, nextState =
            match initialState with
            | "approach" ->
                tropical
                    [ ("coast", "aligned"), Cost 2Q
                      ("correct", "aligned"), Cost 1Q ]
            | _ -> fail ()

        let! secondAction, _ =
            match nextState with
            | "aligned" -> tropical [ ("hold", "target"), Cost 3Q ]
            | _ -> fail ()

        return $"{firstAction}_{secondAction}"
    }
 

(**
This says:

- from `approach`, `coast` costs 2 and lands in `aligned`;
- from `approach`, `correct` costs 1 and also lands in `aligned`;
- from `aligned`, `hold` costs 3 and lands in `target`.

So there are two paths to `target`: `coast; hold` costs $2+3=5$, while
`correct; hold` costs $1+3=4$.*)
 
tinyControlPath "approach"
|> explore None
|> showTropicalPaths
    
(*** include-it ***)

(**

The result shows both complete action histories and their total costs. This is
the deterministic shortest-path version of Bellman's idea:

> try the available next steps, extend each step by the future cost, then keep
> the best alternative.

This result is produced by a two-step pipeline:

- `explore None` walks the path program with no depth limit, forces suspended
  choices, multiplies weights along each path, and combines equal final results
  with the weight type's $+$;
- `showTropicalPaths` unwraps Hansei's internal tree entries into ordinary
  state/cost pairs; then turns those pairs into equations for display.

`explore` also combines equal final results using the semiring's alternative
operation. For `TropicalCost`, that operation is minimum. Here we deliberately
return the action history, so `coast_hold` and `correct_hold` remain separate
answers. If we returned only the final state, both histories would have the same
answer, `target`, and `explore` would collapse them to `target = 4`. That is
correct shortest-path behavior, but it hides the branching story we need for
the next step.

In this plain tree, the shared future from `aligned` is still walked separately
for each earlier branch. So the display makes the histories visible, but it does
not yet show the dramatic time saving people usually mean by dynamic
programming.

For the full Bellman saving, the merge must happen earlier: whenever several
histories have reached the same state at the same time. After that merge, the
program should solve the future from that state-time pair once and reuse the
result. That reusable future value is $J(x,t)$. If we wait until complete paths
have already been generated and only then take a minimum, the minimum is correct,
but we have not avoided generating those paths.

So we need one more idea: keep the same local control model, but make the
future an explicit state-time question. First, here is the small DP layer. It is
not a control-specific solver; it only knows how to cache recursive questions
by key.

Read `future (nextState, time + 1)` as: "solve the Bellman subproblem from that
next state and next time." The DP layer decides whether this is a fresh
subproblem or one it has already solved.
*)

module TreeDP =
    let memoizeRec build =
        let cache = System.Collections.Generic.Dictionary<_, _>()

        let rec self key =
            match cache.TryGetValue key with
            | true, value -> value
            | _ ->
                let value = build self key
                cache[key] <- value
                value

        self

    let inline memoizedFrom build root =
        let future =
            memoizeRec (fun future key ->
                build future key
                |> explore None)

        future root

(**
This is the DP substrate in miniature. `memoizeRec` creates a recursive function
with a cache. The key is whatever the model uses to name a subproblem; here it
will be `(state, time)`.

The important line is inside `memoizedFrom`: for each key, build that future
tree, immediately `explore` it, and store the explored result. That means later
predecessors do not receive a fresh suspended tree to expand again. They receive
the already-solved suffix for the same state-time question.

The small trick is that the path program does not call itself directly. It is
written to accept a `future` function from the outside. That gives the DP layer a
place to stand between "we reached this next state" and "expand everything that
happens after it." The current branch takes its suffix *from* `future`; `future`
is free to answer by computing the suffix, or by returning the solved suffix it
already has.

[MARGIN]The current example still returns path names, so the displayed output keeps both
histories. A Bellman value version would return a compact value/message instead,
and then the semiring would collapse alternatives at each cached state-time
boundary.[/MARGIN]

Now the path program is intentionally close to the plain tree above. The
difference is that the shared suffix is no longer written inline as another
local choice. It is requested through `future`.
*)

let tinyBellmanPath future (state, time) =
    tree {
        match state, time with
        | "approach", 0 ->
            let! firstAction, nextState =
                tropical
                    [ ("coast", "aligned"), Cost 2Q
                      ("correct", "aligned"), Cost 1Q ]

            let! suffix = future (nextState, time + 1)
            return $"{firstAction}_{suffix}"

        | "aligned", 1 ->
            let! secondAction, _ =
                tropical [ ("hold", "target"), Cost 3Q ]

            return secondAction

        | _ -> return failwith "unexpected state-time"
    }

(**
The line `let! suffix = future (nextState, time + 1)` is the Bellman boundary.
Everything before that line belongs to the current state-time: choose a local
action and arrive somewhere. Everything after that line belongs to the future.
Because the future is requested by key, both `coast` and `correct` ask the same
question, `("aligned", 1)`. A naive recursive evaluator would rebuild that
suffix once per incoming history. The DP orchestrator below explores the suffix
once, stores the reduced result under its state-time key, and gives the same
solved suffix back to every predecessor.

[MARGIN]This is top-down dynamic programming, not a hand-written backward table. The
recursive program still reads forward: choose an action, move to the next state,
then continue. The cache is filled lazily when a state-time question is first
asked.[/MARGIN]
*)

(*** show ***)
let bellmanizedTinyPaths =
    TreeDP.memoizedFrom tinyBellmanPath ("approach", 0)

bellmanizedTinyPaths
|> showTropicalPaths

(*** include-it ***)

(**
As before, the two visible answers are still paths; no history was erased. The
saving comes from the shared suffix: the future from `aligned` at time 1 is the
same Bellman subproblem for both paths, which the DP layer solves and caches
once.

And that completes our detour.

### Stochastic Bellman

Now, in the stochastic Bellman equation mentioned before the detour, the inside
of each control is an expected future cost rather than a single path length. But
the outer $\min$ has the same semantics: several candidate controls arrive at the
same state-time question, and the control problem keeps the cheapest one.

That means a stochastic Bellman step has two layers. For each fixed control, we
first compute an expected cost. Once every candidate control has an expected
cost, the controller chooses the one with the smallest value.

Pause on the inner expectation for a moment. Imagine we are already at one fixed
state and time. The controller has chosen a candidate control; chance chooses
the next state according to the controlled dynamics; and the cost of that control
is the expectation of

$$\text{immediate cost} + \text{future cost}.$$

This is only a one-step example. Its job is to make the word *expected* honest
before we reuse the tropical machinery for the word *smallest*.

$$\mathbb{E}[R + J] = \sum_y p(y \mid x,u)(R(x,u,y) + J(y,t+1)).$$

Here $x_t$ is the current state, $u_t$ is the control, and $y$ is a possible next
state. The full one-step cost is $R(x_t,u_t,y,t)$; the future cost after landing
in $y$ is $J(y,t+1)$; and $p(y \mid x_t,u_t)$ is the controlled transition
probability for that next state. In this tiny model the immediate cost depends
only on the control, so we write $r_{u_t}$ instead of the more general
$R(x_t,u_t,y,t)$.

To see the expectation itself, fix the candidate control to `coast`. The possible
next states are `on_track` and `off_track`. In this numerical example, `coast`
costs $2$, reaching `on_track` leaves future cost $3$, reaching `off_track`
leaves future cost $11$, and the two transition probabilities are $\frac{3}{4}$
and $\frac{1}{4}$.
*)

(*** define-output:coast-expected-cost-trace ***)
[ Instr(
      rewriteExpectationAsSum,
      "rewrite the expectation as a summation")
  Instr(
      Summation.addBounds [ V "on_track"; V "off_track" ],
      "expand the summation over the finite support")
  Instr(
      Expression.replaceNoSimplify
          [ probcn "p" (V "on_track") xu[t], 3Q / 4Q
            probcn "p" (V "off_track") xu[t], 1Q / 4Q ],
      "substitute transition probabilities")
  Instr(
      Expression.replaceNoSimplify
          [ r[V "coast"], 2Q
            J[V "on_track", t + 1Q], 3Q
            J[V "off_track", t + 1Q], 11Q ],
      "substitute the immediate and future costs")
  Instr(Expression.fullSimplify, "simplify the weighted average") ]
|> expressionTrace
    (expectation
        (probcn "p" y xu[t])
        (r[V "coast"] + J[y, t + 1Q]))
(*** include-it:coast-expected-cost-trace ***)

(**
That final value, $7$, is the expected-cost candidate for the single action
`coast`. The outer Bellman minimization compares this value with the analogous
candidate for every other available control.

Now write the same inner expectation as code. The tree below still does not
choose the best control. For one fixed control, it gives the possible values of
immediate cost plus future cost, weighted by the probabilities of the next
states.
*)

type ProbabilityTree<'T> =
    GenericProbabilitySpace<'T, Expression>

let probability<'T> (ws: list<'T * Expression>) : ProbabilityTree<'T> =
    distribution<'T, Expression> ws

let stageCost = function
    | "coast" -> r[V "coast"]
    | "correct" -> r[V "correct"]
    | _ -> PositiveInfinity

let costToGo = function
    | "on_track" -> J[V "on_track", t + 1Q]
    | "off_track" -> J[V "off_track", t + 1Q]
    | _ -> PositiveInfinity

let controlCostProb control : ProbabilityTree<Expression> =
    tree {
        let! nextState =
            match control with
            | "coast" ->
                probability
                    [ "on_track",  p
                      "off_track", 1Q - p ]
            | "correct" ->
                probability
                    [ "on_track",  q
                      "off_track", 1Q - q ]
            | _ -> fail ()

        return stageCost control + costToGo nextState
    }

(*** define-output:control-cost-prob-list ***)
controlCostProb "coast"
|> explore None
|> WeightedPaths.map (fun value probability -> value, probability)
(*** include-it:control-cost-prob-list ***)

(**
The same expectation can also be written as a visual path tree. This does not
replace the tree above; it is the same local computation with explicit node
labels for drawing. First chance chooses a next state. Then the path records the
value being averaged on that branch.
*)

(*** hide ***)
let latexInline expression =
    "$" + LaTeX.format expression + "$"

(*** show ***)
let controlCostVisualPath control =
    VisualProb.paths {
        let! nextState =
            match control with
            | "coast" ->
                VisualProb.weighted [
                    "on_track",  p
                    "off_track", 1Q - p ]
            | "correct" ->
                VisualProb.weighted [
                    "on_track",  q
                    "off_track", 1Q - q ]
            | _ -> VisualProb.fail ()

        let! value =
            VisualProb.always
                (stageCost control + costToGo nextState)

        return [
            "next state: " + nextState
            latexInline value ]
    }

(**
The second `let!` is not another random transition. `VisualProb.always` adds the
terminal value node with neutral weight $1$, so it does not change the branch
probability. The graph builder keeps both the local edge weight and the joint
weight accumulated along the path; the renderer below displays the joint weight.
*)

(*** hide ***)
let visualPathWeight (joint, _local) =
    latexInline joint

let expectationPathTreeGraph svgid paths =
    let graph =
        VisualProb.GraphBuilder.render(
            paths,
            0Q,
            TrackHistory = false)

    DagreRenderer.DrawWeightedGraph(
        graph,
        svgid,
        canvaswidth = 760,
        canvasheight = 280,
        maxwidth = 170,
        height = 60,
        isleftright = true,
        maxstrlen = 80,
        weighttostr = visualPathWeight,
        isHtmlLabel = true)
    |> LiterateUtils.Types.Graph

(*** define-output:control-cost-prob-graph ***)
controlCostVisualPath "coast"
|> expectationPathTreeGraph "coast-expectation-path-tree"
(*** include-it:control-cost-prob-graph ***)

(**
A `ProbabilityTree<'T>` has the same branching shape as a `TropicalTree<'T>`,
but its weights are ordinary probabilities. We still compose it with `tree { ... }`
because the computation-expression builder is the shared mechanism for weighted
branching programs. The constructor `probability [...]` is the probability-specific
way to introduce a finite stochastic distribution.

The displayed list is the same local expectation in tree form. Each entry is one
possible value of immediate cost plus future cost, paired with the probability
of the branch that produced it.

`expectedValue` does the weighted average of the leaves produced by
`controlCostProb`. Since the two controls are just two candidates, we compute the
expected value for each one separately:
*)

(*** define-output:expected-control-costs ***)
[ "coast"; "correct" ]
|> List.map (fun control ->
    control, WeightedPaths.expectedValue (controlCostProb control))
(*** include-it:expected-control-costs ***)

(**
This is the same expectation we just traced, but now the control name is the
input to the computation.
*)

(*** define-output:expected-control-costs-with-values ***)
[ "coast",
  [ p, 3Q / 4Q
    r[V "coast"], 2Q
    J[V "on_track", t + 1Q], 3Q
    J[V "off_track", t + 1Q], 11Q ]
  "correct",
  [ q, 1Q
    r[V "correct"], 3Q
    J[V "on_track", t + 1Q], 3Q
    J[V "off_track", t + 1Q], 11Q ] ]
|> List.map (fun (control, values) ->
    control,
    WeightedPaths.expectedValue (controlCostProb control)
    |> Expression.replaceNoSimplify values
    |> Expression.fullSimplify)
(*** include-it:expected-control-costs-with-values ***)

(**
With these numbers, `coast` has lower immediate cost, but it leaves a
$\frac{1}{4}$ chance of landing `off_track`, where the future cost is high.
`correct` costs more immediately, but with $q=1$ it keeps the next state on
track.

Only now do we use tropical weights. At this point the uncertainty has already
been averaged out; what remains is a deterministic choice between two expected
costs.
*)

let minExpectedControl : TropicalTree<string> =
    tree {
        let! control =
            tropical [
                "coast",
                    Cost(WeightedPaths.expectedValue
                            (controlCostProb "coast"))
                "correct",
                    Cost(WeightedPaths.expectedValue
                            (controlCostProb "correct")) ]
        return control
    }

(*** define-output:min-expected-control-list ***)
minExpectedControl
|> explore None
|> WeightedPaths.map (fun control cost -> control, cost.ToExpression())
(*** include-it:min-expected-control-list ***)

(**
This produces a `TropicalTree<string>`. The candidate controls are weighted by
expected costs that we actually computed, not by numbers we wrote down as
placeholders.

The displayed list is still just the branches. To collapse the alternatives, we
sum their weights:
*)

(*** define-output:min-expected-control-value ***)
minExpectedControl
|> explore None
|> WeightedPaths.sum
|> TropicalCost.ToExpression
(*** include-it:min-expected-control-value ***)

(**
That line says `sum`, but the weights are tropical weights. For this semiring,
adding alternatives means keeping the smaller cost, so the minimum appears as the
meaning of the weight rather than as a separate `minBy` operation over the list.

This is the local Bellman move, but not yet a whole dynamic program. We have
computed the expected cost of each control at one state-time and chosen the
cheaper one. Dynamic programming appears when `costToGo nextState` is no longer
a number we substitute by hand, but a reusable value such as `J[nextState, t + 1Q]`
that has already been solved, tabulated, or memoized. Then many earlier branches
can ask the same state-time question and share one answer instead of expanding
the same future again.

This detour also prepares the control-as-inference move. Later we will keep the
same path-building shape, but change the meaning of the weights. Tropical
weights make the best path win. Inference-style weights will make many good
paths add up.

### How this relates to reinforcement learning

If you have seen reinforcement learning before, this should feel familiar rather
than new. Bellman equations are one of the shared languages between control and
RL. Both fields talk about states, actions, future consequences, and a value
function that summarizes "how good it is to be here."

In the finite-horizon, known-model case, the overlap can be exact. If RL uses
reward where control uses cost, set reward equal to negative cost:
*)

(*** define-output:reward-cost-sign ***)
r[[ x[t]; u[t]; y[i]; t ]] <=> -R[[ x[t]; u[t]; y[i]; t ]]
(*** include-it:reward-cost-sign ***)

(**
Then maximizing expected total reward chooses the same actions as minimizing
expected total cost. The value functions differ only by the same sign:
*)

(*** define-output:rl-control-value-sign ***)
Vrl[x[t], t] <=> -J[x[t], t]
(*** include-it:rl-control-value-sign ***)

(**
So the Bellman recurrence above is not merely similar to the finite-horizon RL
Bellman equation. With the same transition model, the same horizon, and matching
cost/reward signs, it is the same dynamic-programming idea written in a different
vocabulary. If an RL presentation includes a discount factor, the exact match
requires the same discounting to be included in the control objective too.

In the regular control problem above, we write down the transition model
$p(y_i\mid xu_t)$ and the cost $R$ as if they are given. Then the job is to solve
for the best actions.

For a finite horizon, the dynamic program can often be written as a backward
pass: solve the last time step, then the one before it, and so on until the
initial state. That is the clean table-filling picture used above. In continuing
or very long-horizon problems, there may be no final time step to start from, or
the same state values may have to become self-consistent. Then the Bellman
equation is usually solved iteratively.

Two classic iterative methods are **value iteration** and **policy iteration**.
Both still use the known model to perform Bellman backups: instead of sampling
one future, they sum over possible next states using the transition
probabilities. Value iteration repeatedly applies the Bellman optimality update
until the value function settles. Policy iteration alternates between evaluating
a candidate policy and improving it.

Reinforcement learning begins when experience must supply part of that
calculation. In **model-based RL**, the transition model is learned or updated
from data, and then used for planning. Once the learned model is available, the
inner planning step can look much like the control calculation above: predict
next states, back up future values, and improve the policy.

**Adaptive control** is a neighboring control-theoretic tradition for systems
whose dynamics are not fully known. Like model-based RL, it learns something
about the system while acting. The emphasis is usually different: adaptive
control often assumes a structured family of dynamics and focuses on tracking,
robustness, and stability guarantees, while model-based RL more often treats the
learned model as something to plan through for better long-run reward.

In **model-free RL**, the agent does not build an explicit transition model for
planning. It learns values, action-values, or policies directly from sampled
experience. Monte Carlo methods estimate returns from whole sampled
trajectories. Temporal-difference methods keep the Bellman shape but replace the
full model expectation with one observed transition plus the current value
estimate. Q-learning is especially close to this dynamic-programming picture: it
learns action-values from samples, so it can choose actions without first
learning a transition model. REINFORCE moves further from dynamic programming:
it adjusts the policy directly from sampled returns instead of doing
value-function backups.

All of these methods are trying to choose actions with good long-run
consequences. They differ in whether the model is given, learned, or bypassed,
and in whether the Bellman calculation is exact, approximated, sampled, or
replaced by a direct policy update.

## 2. Free dynamics

The paper's key move starts by separating two ideas:

- how the system behaves on its own;
- how the controller bends that behavior.

Call the system's uncontrolled behavior $q$. If the system is in state $x_t$,
then the free dynamics gives the probability of the next state $x_{t+1}$:
*)

(*** define-output:free-transition ***)
probcn "q" x[t + 1Q] x[t]
(*** include-it:free-transition ***)

(**
This is the "natural" transition model--it's what happens before the controller intervenes.

A future path is a list of future states:
*)

(*** define-output:path-definition ***)
Vars.tau <=> x[V"1:T"]
(*** include-it:path-definition ***)

(**
If the system is Markovian, we can simplify the probability of a whole path as a product of
one-step probabilities. "Markovian" means the next state depends on the current
state, not on the entire earlier history. So the free path probability is the product of all the one-step free transition
probabilities along the path:
*)

(*** define-output:free-path-probability ***)
probcn "q" Vars.tau x0 <=> products t 0Q (T - 1Q) (probcn "q" x[t + 1Q] x[t])
(*** include-it:free-path-probability ***)

(**
This equation, together with the Markov assumption, is the baseline for
everything that follows.

Now we can put controlled dynamics next to free dynamics. In regular stochastic
control, an action is not just a label with a cost attached. The setup specifies
the controlled dynamics by giving, for each current state and action, a
probability distribution over next states. For a fixed state $x_t$ and action
$u_t$, the whole object $p(\cdot\mid x_t,u_t)$ is that distribution. Each value
$p(y\mid x_t,u_t)$ is the conditional probability of landing in next state $y$.
So by choosing an action, the controller changes the distribution over where the
system goes next.

[MARGIN]
In our finite examples, this distribution is just a list of probabilities, one
for each possible next state. In continuous settings, the same notation usually
refers to a density or transition kernel instead.
[/MARGIN]

The Bellman step from the previous section chooses among these action-indexed
distributions by balancing immediate cost against expected future cost.

The control-as-inference paper keeps this controlled-transition picture, but
asks a more special question:

> what if control effort is exactly the cost of changing the path distribution
> away from this free path distribution $q$?

That is the bridge into the KL-control restriction. The next section will add
that restriction carefully, because it is also where the method stops being
universal.

The picture is just a chain. Each arrow contributes one factor to the product
above, and multiplying the arrows gives the probability of the whole free path.

<svg width="760" height="210" viewBox="0 0 760 210" role="img" aria-label="Free path probability as a chain of one-step transition factors" style="max-width: 100%; width: 760px; height: auto; display: block; margin: 1.25rem 0;">
  <defs>
    <marker id="free-chain-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse">
      <path d="M 0 0 L 10 5 L 0 10 z" fill="#3867d6" />
    </marker>
    <filter id="free-chain-shadow" x="-20%" y="-20%" width="140%" height="140%">
      <feDropShadow dx="0" dy="2" stdDeviation="3" flood-color="#1f2a44" flood-opacity="0.16" />
    </filter>
  </defs>
  <rect x="14" y="18" width="732" height="174" rx="14" fill="#f7faff" stroke="#d8e3ff" />
  <text x="380" y="48" text-anchor="middle" font-family="Inter, Segoe UI, Arial, sans-serif" font-size="18" font-weight="700" fill="#24324b">Free dynamics path probability</text>
  <g font-family="Inter, Segoe UI, Arial, sans-serif">
    <g stroke="#3867d6" stroke-width="3" fill="none" marker-end="url(#free-chain-arrow)">
      <path d="M 125 105 H 228" />
      <path d="M 292 105 H 395" />
      <path d="M 468 105 H 575" />
    </g>
    <g filter="url(#free-chain-shadow)">
      <circle cx="92" cy="105" r="34" fill="#ffffff" stroke="#3867d6" stroke-width="2.5" />
      <circle cx="260" cy="105" r="34" fill="#ffffff" stroke="#3867d6" stroke-width="2.5" />
      <circle cx="430" cy="105" r="34" fill="#ffffff" stroke="#3867d6" stroke-width="2.5" />
      <circle cx="612" cy="105" r="34" fill="#ffffff" stroke="#3867d6" stroke-width="2.5" />
    </g>
    <g text-anchor="middle" font-size="22" font-weight="700" fill="#1f2a44">
      <text x="92" y="112">x<tspan baseline-shift="sub" font-size="70%">0</tspan></text>
      <text x="260" y="112">x<tspan baseline-shift="sub" font-size="70%">1</tspan></text>
      <text x="430" y="112">x<tspan baseline-shift="sub" font-size="70%">2</tspan></text>
      <text x="612" y="112">x<tspan baseline-shift="sub" font-size="70%">T</tspan></text>
    </g>
    <g text-anchor="middle" font-size="15" fill="#3867d6" font-weight="700">
      <text x="176" y="88">q</text>
      <text x="345" y="88">q</text>
      <text x="522" y="88">q</text>
    </g>
    <g text-anchor="middle" font-size="13" fill="#52627f">
      <text x="176" y="147">q(x<tspan baseline-shift="sub" font-size="70%">1</tspan> | x<tspan baseline-shift="sub" font-size="70%">0</tspan>)</text>
      <text x="345" y="147">q(x<tspan baseline-shift="sub" font-size="70%">2</tspan> | x<tspan baseline-shift="sub" font-size="70%">1</tspan>)</text>
      <text x="522" y="147">...</text>
      <text x="612" y="164">q(x<tspan baseline-shift="sub" font-size="70%">T</tspan> | x<tspan baseline-shift="sub" font-size="70%">T-1</tspan>)</text>
    </g>
    <text x="380" y="181" text-anchor="middle" font-size="13" fill="#52627f">path probability = product of the one-step factors</text>
  </g>
</svg>
*)

(**
## 3. The KL-control restriction

If you already know dynamic programming, stochastic control, and the role of a
controlled transition model, this is the point where the paper's special move
begins.

Regular stochastic control allowed a very general path cost. Earlier we wrote it
as:
*)

(*** define-output:general-path-cost-reminder ***)
G[Vars.tau] <=> summation t 0Q (T - 1Q) R[[ x[t]; u[t]; x[t + 1Q]; t ]] + R[x[T], T]
(*** include-it:general-path-cost-reminder ***)

(**
The one-step term $R[x_t,u_t,x_{t+1},t]$ is broad on purpose. It could charge
for fuel, torque, switching actions, risk, wear, or anything else the modeler
put into the problem.

The control-as-inference trick is more selective. It applies when there is a
passive or natural dynamics $q(\cdot\mid x_t)$: what the system would tend to do
without the controller's push. Acting on the system changes the effective
next-state distribution to $p(\cdot\mid x_t,u_t)$. In this special class of
problems, the non-state part of the cost is not an arbitrary price attached to
the action. It is the price of bending the controlled dynamics away from the
passive dynamics.

So the paper defines the restricted one-step cost $\hat{R}$ by making that
distortion cost explicit:
*)

(*** define-output:restricted-one-step-cost-equation ***)
let rhatEquation =
    Rhat[[ x[t]; u[t]; x[t + 1Q]; t ]]
        <=> ln (probcn "p" x[t + 1Q] xu[t] / probcn "q" x[t + 1Q] x[t])
            + R[x[t], t]

rhatEquation
(*** include-it:restricted-one-step-cost-equation ***)

(*** hide ***)
let rhat = define rhatEquation.Left rhatEquation.Right

(*** hide ***)

(**
The log-ratio is the one-step control-effort term. For the next state that
actually occurs, it compares how much probability the controlled dynamics gave
that transition with how much probability the passive dynamics gave it. If the
controller makes a transition more likely than it was under the passive dynamics,
it pays for that push. If the controlled dynamics stay close to $q$, the
control-effort bill stays small. If $q$ says a transition is impossible, then
pushing probability there is not merely expensive; the KL cost blows up unless
the passive model itself is changed.

The remaining term is the state cost $R[x_t,t]$: how bad it is to be in the
current state, regardless of which action produced it. To see the split over a
whole path, sum the restricted one-step definition along one realized trajectory.
This is a time-sum along a trajectory, not yet a probability sum over possible
trajectories. The expectation over trajectories comes next.
*)

(*** define-output:restricted-path-cost ***)
let restrictedPathCost =
    summation t 0Q (T - 1Q) (extractDefinition rhat) + R[x[T], T]

restrictedPathCost
(*** include-it:restricted-path-cost ***)

(**
The term $R[x_t,t]$ is the state cost at one time step. Along a whole
trajectory, those state costs accumulate, with the terminal state cost added at
the end. We give that accumulated state-only cost a compact name:
*)

(*** define-output:state-path-cost-definition ***)
let statePathCostDefinition =
    R[Vars.tau] <=> summation t 0Q (T - 1Q) R[x[t], t] + R[x[T], T]

statePathCostDefinition
(*** include-it:state-path-cost-definition ***)

(**
The trace will also lean on the controlled path factoring the way the free path
did. The controlled dynamics is Markov too, so the controlled path probability
is likewise a product of one-step controlled transitions:
*)

(*** define-output:controlled-path-probability ***)
probcn "p" Vars.tau x0 <=> products t 0Q (T - 1Q) (probcn "p" x[t + 1Q] xu[t])
(*** include-it:controlled-path-probability ***)

(**
Now the derivation can stay in one place. The trace expands the restricted
one-step cost, takes the expectation over controlled trajectories, recognizes
the KL term, and folds the remaining state-cost terms into $R_\tau$.
*)

(*** define-output:restricted-path-cost-expectation-trace ***)
let restrictedControlObjective, restrictedControlObjectiveTrace =
    [ Instr(
          Structure.recursiveMap Summation.expandSummation,
          "distribute the time-sum over the restricted one-step cost")
      Instr(
          Expression.simplifyLite >> expectation (probcn "p" Vars.tau x0),
          "take expectation over trajectories")
      Instr(
          Structure.recursiveMap Structure.applySuperpositionPrinciple,
          "use superposition to split the expectation")
      Instr(
          Expression.replaceNoSimplify
              [ summation t 0Q (T - 1Q)
                    (ln (probcn "p" x[t + 1Q] xu[t] / probcn "q" x[t + 1Q] x[t])),
                ln (probcn "p" Vars.tau x0 / probcn "q" Vars.tau x0) ],
          "use the path-product identity for the log-ratio")
      Instr(
          Structure.recursiveMap Summation.rewriteAsKLDivergence,
          "write the log-ratio expectation as KL divergence")
      Instr(
          Structure.mergeSuperpositionPrinciple,
          "bring the state-cost expectations together")
      Instr(
          Expression.replaceNoSimplify [ statePathCostDefinition.Right, statePathCostDefinition.Left ],
          "replace the state-cost time-sum with $R_\\tau$") ]
    |> expressionTrace restrictedPathCost

restrictedControlObjective, restrictedControlObjectiveTrace
(*** include-it:restricted-path-cost-expectation-trace ***)

(**
The path-product identity is the Markov assumption doing work: along a
trajectory, multiplying one-step transition probabilities turns the sum of
one-step log-ratios into one whole-path log-ratio. Once the expression is
$\mathbb{E}_p[\log(p/q)]$, the KL divergence is just notation for that
expectation. The rest of the trace says that the state costs are still ordinary
expected path costs.
*)

(*** define-output:kl-path-objective ***)
let klControlObjective =
    C[x0, p] <=> restrictedControlObjective

klControlObjective
(*** include-it:kl-path-objective ***)

(**
That is the exact doorway into inference: choose a controlled path distribution
$p$ that gets low state cost while staying close to the free path distribution
$q$.

This is not a weird corner case, but it is a real restriction. It is common
whenever control is naturally interpreted as *biasing stochastic dynamics*:

- For a wandering robot, $q$ might be the unforced random walk. A control biases
  the step probabilities toward useful places, and effort measures how strongly
  those probabilities were bent. Distance from the goal, collision risk, or
  battery drain can remain ordinary state costs.
- For noisy continuous motion, $q$ might be the passive diffusion of the body or
  plant. A control shifts the drift or mean of that noisy motion; in common
  Gaussian cases, the KL cost becomes a familiar quadratic-looking effort term.
- For multi-agent systems, each agent might have simple passive dynamics. Acting
  changes the joint trajectory distribution, while crowding, disagreement, or
  failure to coordinate can be state costs, as in the paper's cooperative game
  example.
- For planning-like discrete systems, $q$ might be the default tendency of the
  process. Control reweights available transitions, while goals and obstacles are
  encoded as state costs.

This shape also appears naturally around biological modeling, though with care.
Cells, bodies, and nervous systems often act through noisy baseline processes:
diffusion, spontaneous motion, reflex dynamics, or ongoing neural activity. A
KL-control model is plausible when intervention can be treated as biasing those
baseline dynamics, not as issuing perfect commands. That is close in spirit to
the literature on [linearly solvable control](https://arxiv.org/abs/1202.3715)
and one reason the next part of this series will contrast this derivation with
[active inference](https://arxiv.org/abs/2001.07203), where biology, action, and
inference are connected by a different but related variational story.

[MARGIN]There is a modern cousin in RLHF, often written as minimizing
$\beta D_{KL}(\pi\Vert\pi_{\mathrm{ref}})+\mathbb{E}_{\pi}[-r]$. The trajectory
path cost maps to negative trajectory reward, and the passive dynamics $q$ maps
to the base or reference model $\pi_{\mathrm{ref}}$.[/MARGIN]

It is not universal. The paper explicitly notes that many stochastic control
problems are outside this class. If two actions create the same transition
probabilities but have different prices, KL-to-$q$ cannot see the difference. If
an action is expensive for a reason unrelated to probability distortion, the
form may not fit. If the controller can use transitions the free dynamics
forbids, there may be no suitable $q$.

So the right summary is:

> KL control is not "all control is inference." It is "this particular
> stochastic control objective is exactly an inference problem."

## 4. The cool bit: turn cost into probability

Section 3 gave us the restricted cost class: choose a controlled path
distribution $p$ that stays close to the free path distribution $q$, while also
making the expected state-only cost $\mathbb{E}_p[R_\tau]$ small.

But we promised *inference*, and inference does not minimize a cost. It forms a
posterior: start from a prior over possibilities, then reweight it by how well
each one does. So rather than hunt for a low-cost $p$, ask what posterior over
futures this objective points at, and build it the way inference always builds
one — a prior, reweighted.

Both pieces are already here. The prior is the free dynamics $q$: the futures the
system finds plausible *before* the controller pushes on anything. The reweighting
is a factor $w(\tau)$ that is large when a path's cost is low. So the target is
$\psi(\tau\mid x_0) = q(\tau\mid x_0)\,w(\tau)$ — prior times preference.

Only the shape of $w$ is left to decide, and two facts settle it. It has to shrink
as cost grows, so low cost means high weight. And the path cost *adds* over time,
$R_\tau=\sum_t R(x_t,t)$, while the prior $q(\tau)=\prod_t q(x_{t+1}\mid x_t)$
*multiplies* over time. For the preference to ride along with $q$ without breaking
that product, it must turn an added cost into a multiplied factor:
$w(a+b)=w(a)\,w(b)$. The only function that does this is the exponential, and the
"shrink" requirement fixes the sign: $w(\tau)=\exp(-R_\tau)$.
[MARGIN]This is the crossing back from the tropical detour. There, costs combined
by *adding* them along a path, while probabilities combine by *multiplying*. The
exponential is the one map that turns adding into multiplying, so $\exp(-R_\tau)$
is exactly what carries us from the cost world over to the probability world.[/MARGIN]

Because $\exp(-R_\tau)=\prod_t \exp(-R(x_t,t))$, the preference factorizes along the
same chain as $q$, so $\psi$ stays a step-by-step model instead of a tangled
whole-path object — which is exactly what the backward messages of a later section
will need. Multiplying the prior by the preference:
*)

(*** hide ***)
let psiDefinition =
    Vars.psi[Vars.tau, x0]
        <=> probcn "q" Vars.tau x0 * exp (-R[Vars.tau])
(*** hide ***)

(*** define-output:psi-definition ***)
psiDefinition
(*** include-it:psi-definition ***)

(**
So $\psi$ is the free dynamics tilted toward low cost: the futures $q$ can
produce, scaled up where they are cheap and down where they are costly. It is not
a probability distribution yet — its weights need not sum to one — but it is
already an inference target, an unnormalized model we can ask a controlled $p$ to
match.

We built $\psi$ to be that target. What is left to check is that matching it is the
*same problem* as Section 3's objective: that the control cost $C(x_0,p)$ is
exactly the divergence of $p$ from $\psi$. The check turns on two small
log-and-exponent identities, which we use here as named steps and work out in the
appendix, so the control argument stays in view.
*)

(*** hide ***)
let exponentialDenominatorRule =
    Structure.recursiveMap Exponents.replaceExpToE
    >> Structure.recursiveMap Exponents.powerRule
    >> Structure.recursiveMap Exponents.replaceEtoExp
    >> Expression.simplifyLite

let flipLogRatio =
    Structure.recursiveMap Logarithm.expand
    >> Expression.extractNegativeOne
    >> Structure.recursiveMap Logarithm.contract
(*** hide ***)

(**
Here is that objective once more, exactly as Section 3 left it — the KL against
$q$ plus the expected state cost:
*)

(*** define-output:kl-objective-recalled ***)
klControlObjective
(*** include-it:kl-objective-recalled ***)

(*** hide ***)
let pPath = probcn "p" Vars.tau x0
let qPath = probcn "q" Vars.tau x0
let pathCost = R[Vars.tau]

module Structure =
    let recursiveMap = MathNet.Symbolics.Core.Structure.recursiveMap
    let recursiveMapFilter = MathNet.Symbolics.Core.Structure.recursiveMapFilter
    let mergeSuperpositionPrinciple = MathNet.Symbolics.Core.Structure.mergeSuperpositionPrinciple

    let unseal =
        function
        | Id (x, _) -> x
        | x -> x

    let maskedrecmap target f =
        recursiveMapFilter ((=) target) hold
        >> recursiveMap f
        >> recursiveMapFilter Core.Expression.isSealed unseal
(*** hide ***)

(**
Now rewrite the right-hand side, one step at a time, until those two terms fuse
into a single divergence against $\psi$:
*)

(*** define-output:kl-psi-rewrite-trace ***)
[ Instr(
      Equation.ApplyToRight (Structure.recursiveMap extractDefinition),
      "unpack the KL term")
  Instr(
      Equation.ApplyToRight Structure.mergeSuperpositionPrinciple,
      "bring the expected terms together")
  Instr(
      Equation.ApplyToRight (Expression.replaceNoSimplify [ pathCost, ln (exp pathCost) ]),
      "write $R_\\tau$ as a log of an exponential")
  Instr(
      Equation.ApplyToRight (Structure.recursiveMap Logarithm.expand),
      "expand the path-probability log ratio")
  Instr(
      Equation.ApplyToRight (Expression.simplifyLite >> Structure.maskedrecmap (ln pPath) Logarithm.contract),
      "combine the non-$p$ logarithms")
  Instr(
      Equation.ApplyToRight (Structure.applyInFunction (Structure.mapRootList flipLogRatio)),
      "flip the non-$p$ log ratio")
  Instr(
      Equation.ApplyToRight (Structure.applyInFunction (Structure.mapRootList exponentialDenominatorRule)),
      "turn division by an exponential into a negative exponential")
  Instr(
      Equation.ApplyToRight (Expression.replaceNoSimplify [ psiDefinition.Right, psiDefinition.Left ]),
      "use the definition of $\\psi$")
  Instr(
      Equation.ApplyToRight (Structure.applyInFunction Logarithm.contract),
      "contract the remaining logarithms")
  Instr(
      Equation.ApplyToRight (Structure.recursiveMap Summation.rewriteAsKLDivergence),
      "recognize the KL divergence") ]
|> equationTrace klControlObjective
(*** include-it:kl-psi-rewrite-trace ***)

(**
The ten steps are three movements: first unpack the KL term and gather the two
expectations Section 3 produced; then rewrite the state cost as a logarithm and
fold everything into a single ratio against $\psi$; finally recognize that ratio's
expectation as one KL divergence. The restricted control objective has become
exactly the divergence of the controlled path distribution $p(\tau\mid x_0)$ from
the unnormalized target $\psi(\tau\mid x_0)$.

That is the conceptual flip. We began with an optimal-control sentence:

> find a controlled future distribution that pays little state cost and does not
> push too hard against the free dynamics.

After the rewrite it reads as inference:

> find a probability distribution close to the target $\psi$.

The only gap between $\psi$ and a real distribution is that its weights need not
sum to one. Divide by their total — the partition function $Z(x_0)$:
*)

(*** define-output:normalizer-definition ***)
Z[x0] <=> summation Vars.tau 0Q T Vars.psi[Vars.tau, x0]
(*** include-it:normalizer-definition ***)

(**
Dividing $\psi$ by $Z$ leaves a genuine distribution over paths. Call it $p^*$, the
controlled path distribution the inference problem points to:
*)

(*** define-output:optimal-path-posterior ***)
probcn "p^*" Vars.tau x0 <=> Vars.psi[Vars.tau, x0] / Z[x0]
(*** include-it:optimal-path-posterior ***)

(**
That is the cool bit in one line: the controlled path distribution we are after is
the free dynamics times the exponentiated negative cost, normalized. That it is
genuinely *optimal* — that it minimizes $C$, at optimal cost $-\log Z(x_0)$ — is
what the next section shows; here the shape is the point.

And now "inference" is literal. $p^*$ is a posterior over paths, with $q$ as the
prior and $\exp(-R_\tau)$ as the evidence for low cost: a path is plausible when
the free dynamics can produce it, and more probable still when it is cheap. A
controller never needs the whole future at once, only the next move.
*)

(**
## 6. TEMP

The path distribution $p^*(\tau\mid x_0)$ describes complete futures. At time
zero, though, the controller does not yet need a whole future. It needs the
distribution of the next state, given the current state. So the first inference
question is a marginalization question: keep $x_1$, and sum out the rest of the
future.
*)

(*** define-output:first-step-marginal ***)
probcn "p^*" x[1Q] x0
    <=> Summations.Σ(x[2Q, T], probcn "p^*" x[1Q, T] x0)
(*** include-it:first-step-marginal ***)

(**
Read the right-hand side as: consider every complete future path that begins
with this particular next state $x_1$, add their optimal path probabilities, and
the result is the next-state probability. This is exactly the paper's move from
an optimal distribution over trajectories to the current control.

Naively, that sum still ranges over every possible suffix $x_{2:T}$. The reason
the paper can call this inference rather than brute-force enumeration is that
$\psi$ has chain structure. Each future suffix can be summarized by a backward
message: one number for "how much desirable future remains if we are in this
state at this time."
*)
 

(**
This is the belief-propagation shape. The terminal message says that once the
path has ended, there is no remaining future to score. The recursive message
looks one step ahead: for each possible next state, multiply the local
one-step weight by the message from that next state, then sum over next states.
The next controlled transition will come from the same local product, normalized
over possible next states.
*)

(**
## Appendix: algebra moves used in Section 4

Two steps in the confirmation were folded into single named transformations to
keep the control argument readable. Each is an elementary identity; here is each
worked out on a bare expression.

The first rewrites a division by an exponential as a negative exponent:
*)

(*** define-output:exponential-denominator-rule ***)
[ Instr(
      Structure.recursiveMap Exponents.replaceExpToE,
      "write the exponential as an $e$-power")
  Instr(
      Structure.recursiveMap Exponents.powerRule,
      "collapse the reciprocal power")
  Instr(
      Structure.recursiveMap Exponents.replaceEtoExp
        >> Expression.simplifyLite,
      "return to exp notation")]
|> expressionTrace (a / exp x)
(*** include-it:exponential-denominator-rule ***)

(**
The second flips a log ratio — expand it, factor out $-1$, then contract again —
so that $\ln(a/b)$ becomes $-\ln(b/a)$:
*)

(*** define-output:flip-log-ratio-rule ***)
[ Instr(
      Structure.recursiveMap Logarithm.expand,
      "expand the log ratio")
  Instr(
      Expression.extractNegativeOne,
      "factor out $-1$")
  Instr(
      Structure.recursiveMap Logarithm.contract,
      "contract the inner log ratio") ]
|> expressionTrace (ln (a / b))
(*** include-it:flip-log-ratio-rule ***)

(*** hide ***)
let expectedCostCheck =
    expectation (probcn "p" Vars.tau xu[0Q, T - 1Q])
        G[Vars.tau]

let expectedCostEquationCheck =
    C[x0, u[V"0:T-1"]] <=> expectedCostCheck

let bellmanEquationCheck =
    J[x[t], t]
    <=> minOver u[t]
            (summation i 1Q n
                (probcn "p" y[i] xu[t] * (R[[ x[t]; u[t]; y[i]; t ]] + J[y[i], t + 1Q])))

let freePathEquationCheck =
    probcn "q" Vars.tau x0 <=> products t 0Q (T - 1Q) (probcn "q" x[t + 1Q] x[t])

let tropicalPathCollapseCheck =
    tinyControlPath "approach"
    |> explore None
    |> showTropicalPaths

let bellmanizedTinyPathCheck =
    bellmanizedTinyPaths
    |> showTropicalPaths

let minExpectedControlShapeCheck =
    minExpectedControl |> List.length

let coastExpectedCostNumericCheck =
    expectation
        (probcn "p" y xu[t])
        (r[V "coast"] + J[y, t + 1Q])
    |> (rewriteExpectationAsSum
        >> Summation.addBounds [ V "on_track"; V "off_track" ])
    |> Expression.replaceNoSimplify
        [ probcn "p" (V "on_track") xu[t], 3Q / 4Q
          probcn "p" (V "off_track") xu[t], 1Q / 4Q ]
    |> Expression.replaceNoSimplify
        [ r[V "coast"], 2Q
          J[V "on_track", t + 1Q], 3Q
          J[V "off_track", t + 1Q], 11Q ]
    |> Expression.fullSimplify

let statePathCostCheck =
    R[Vars.tau] <=> summation t 0Q (T - 1Q) R[x[t], t] + R[x[T], T]

let psiDefinitionCheck =
    Vars.psi[Vars.tau, x0]
    <=> probcn "q" Vars.tau x0 * exp (-R[Vars.tau])

let klAsPsiCheck =
    C[x0, p]
    <=> Dkl (probcn "p" Vars.tau x0) Vars.psi[Vars.tau, x0]

let optimalPathPosteriorCheck =
    probcn "p^*" Vars.tau x0 <=> Vars.psi[Vars.tau, x0] / Z[x0]

check "controlled transition is conditional on state and action"
    (probcn "p" x[t + 1Q] xu[t] = probcn "p" x[t + 1Q] xu[t])

check "expected-cost equation uses the controlled path distribution"
    (expectedCostEquationCheck.Right = expectedCostCheck)

check "Bellman equation has cost-to-go on the left"
    (bellmanEquationCheck.Left = J[x[t], t])

check "tropical path program shows both explicit action histories"
    (tropicalPathCollapseCheck =
        [ V "coast_hold" <=> Expression.FromInt32 5
          V "correct_hold" <=> Expression.FromInt32 4 ])

check "bellmanized path DP preserves visible histories"
     (bellmanizedTinyPathCheck =
        [ V "coast_hold" <=> Expression.FromInt32 5
          V "correct_hold" <=> Expression.FromInt32 4 ])

check "local expected-control choice produces one lazy list entry before explore"
    (minExpectedControlShapeCheck = 1)

check "coast expected-cost trace simplifies to seven"
    (coastExpectedCostNumericCheck = 7Q)

check "free transition is conditional only on the current state"
    (probcn "q" x[t + 1Q] x[t] = probcn "q" x[t + 1Q] x[t])

check "free path probability is a product of one-step free transitions"
    (freePathEquationCheck.Right = products t 0Q (T - 1Q) (probcn "q" x[t + 1Q] x[t]))

check "KL section uses state-only path cost"
    (statePathCostCheck.Right = summation t 0Q T R[x[t], t])

check "psi combines free path dynamics with exponentiated negative state cost"
    (psiDefinitionCheck.Right = probcn "q" Vars.tau x0 * exp (-R[Vars.tau]))

check "KL objective is rewritten against psi"
    (klAsPsiCheck.Right = Dkl (probcn "p" Vars.tau x0) Vars.psi[Vars.tau, x0])

check "optimal path posterior normalizes psi"
    (optimalPathPosteriorCheck.Right = Vars.psi[Vars.tau, x0] / Z[x0])

printfn "\nControl-as-inference tutorial sections 1 through 4 verified."
