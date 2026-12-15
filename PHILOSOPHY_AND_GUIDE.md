# Simple-Symbolics — Philosophy & Guide

Simple-Symbolics is a symbolic mathematics library built on top of MathNet
Symbolics. It is *not* trying to be another computer algebra system. Its aim is
narrower and more opinionated: **automate the tedium of working math out by hand
while keeping every step legible, composable, and honest.**

The guiding slogan is *whatever you can do by hand, you can do here* — step by
step, symbolic or numeric, with each manipulation visible rather than hidden
inside a solver.

---

## 1. The middle path

There are roughly four ways to do mathematics with a machine's help. They differ
in **what the artifact is** and **where you place your trust**:

| Tool | The artifact is… | You trust… | Cost |
|---|---|---|---|
| **Paper / LaTeX** | a written derivation | yourself, entirely | low, but inert & unchecked |
| **CAS** (SymPy, Mathematica) | an *answer* | the engine (a black box) | low, opaque |
| **Simple-Symbolics** | a *legible derivation* | yourself for the logic; the tool for the manipulation | medium, transparent |
| **Lean / Rocq** | a *certificate* (checked to axioms) | nothing — all of it is verified | high, rigorous |

Simple-Symbolics sits deliberately in the third row. It guarantees that each
symbolic rewrite and each calculation is correct — including on large expressions
where hand-checking is itself error-prone — and it leaves the *logical*
scaffolding (quantifiers, induction, case analysis) to you. It catches the
mechanical and careless mistakes; you own the argument.

This is not a power ranking. The real axis is: **how much of
"objects-and-operations-as-programs" you formalize, and how much of the
manipulation is machine-checked.** Compactness scales with the first; trust with
the second.

---

## 2. Why represent math as manipulable programs

When the *objects* (an expression, an equation) **and** the *operations* (a
rewrite, a derivative, an integration step, a proof strategy) are all first-class
values, you can write programs over them. That buys three things that compound:

- **Generality.** Write an operation once and it covers a whole family. A single
  "apply this rule everywhere structurally" combinator is reused by every rule.
- **Composition.** A multi-step derivation collapses into a short pipeline of
  named moves. The strategy *is* the composition.
- **Extensibility.** You mint exactly the vocabulary your problem needs — new
  constructors, new rules, new combinators — and combine them. A CAS's vocabulary
  is fixed; here it is open.

Paper notation is compact but inert and unchecked. A CAS is powerful but closed.
This approach is compact *and* open *and*, where you build it that way, checked.
In short: **program manipulation extends what you can say compactly.**

A consequence worth stating: **the code is itself pedagogical.** The rewrite rules
read like the rules of the subject, and the library can be built up from scratch
through integration, differential geometry, tensors, and differential equations —
reading the source is a way to learn the method.

---

## 3. An augmentation tool — for humans and LLMs alike

The point is augmentation, not automation. The benefits split cleanly:

**For a human:**
- offloads the tedium of long manipulations,
- prevents careless slips on large expressions,
- and — especially with traced derivations — *forces explicitness*. Writing each
  step down is exactly the discipline experienced mathematicians tend to skip,
  and where subtle gaps hide.

**For an LLM:**
- It keeps the model **honest.** LLMs are fluent at strategy and narrative (which
  a CAS cannot produce) but unreliable at mechanical execution (which is what this
  checks). A wrong assertion cannot be papered over with confident prose: the
  engine has to actually produce the step.
- The division of labor is the whole game. The model supplies the structure —
  "let `d` be an arbitrary prime", the induction, the case split — and the library
  discharges and certifies the algebra. The narrative stays *tethered* to real
  steps.

This is why the tool hits a sweet spot for LLM-assisted math that neither a CAS
nor a proof assistant occupies: it guards the mechanics without forcing you to
formalize everything, and unlike a CAS it keeps the reasoning visible.

---

## 4. Why this and not a CAS (SymPy, Mathematica)?

A CAS is answer-oriented: you ask, it returns a result, and the steps — if there
are any — are incidental. Reach for one when you want **the answer** to a
large-scale computation and you are happy to trust the engine.

Reach for Simple-Symbolics when:

- **the steps are the point** — teaching, building intuition, digesting a paper or
  book line by line, or simply thinking, where a CAS would short-circuit the very
  reasoning you wanted to do;
- **you want a human-shaped method.** Indefinite integration is the classic case:
  a CAS can return a monstrous or non-elementary expression, or miss the tidy
  substitution a person would reach for. A tool that does u-substitution, parts,
  and known tricks the way a human does can succeed where heuristics matter *and*
  show the working;
- **you need to extend the vocabulary** with constructors and rules specific to
  your domain.

The goal is not to out-compute Mathematica. It is to produce the *intuitive,
legible derivation* — and to keep it correct.

---

## 5. Why this and not Lean / Rocq?

Lean and Rocq verify the **entire logical argument** down to the axioms. That is
the right tool when the reasoning itself must be guaranteed — but it costs a great
deal of effort and imposes a "make it typecheck" tax that derails exploration.

The boundary between this tool and a proof assistant is **not expression size** —
size pushes you *toward* this tool (a 200-term derivative is a manipulation task,
and the bigger it is the more the tool helps). The real trigger is:

> **Do the rewrite rules / logical steps themselves have to be trusted or
> verified?**

- If your risk lives in the *algebra* — getting a large manipulation right — this
  tool is the answer.
- If your risk lives in the *logic* — a subtle induction, case-exhaustiveness, an
  equational proof *from axioms* where soundness of each step is the whole content
  — that is Lean/Rocq territory.

A telling example: encoding the group axioms as rewrite rules and proving theorems
from them. You can do it compactly here, and it is a wonderful way to *see* the
axioms as rewrites — but a hand-rolled rewriter does not check that each rule was
applied legally. "It ran without throwing" is not "QED." When the verified theorem
is the deliverable rather than the illustration, use a proof assistant — it makes
the axioms first-class and checks every step.

**They also compose:** draft and explore a proof here, call a CAS for a heavy
sub-computation inside a step, and promote the final result to Lean only if it
must be certified.

---

## 6. A guide to using it

### Setup

In a script (`.fsx`):

```fsharp
#r "nuget: Simple-Symbolics, <current-version>"

open MathNet.Symbolics
open MathNet.Symbolics.Utils        // fmt, setLatex/setInfix, hold
open MathNet.Symbolics.NumberProperties  // primes, gcd, factorisation
open Core                           // expressions, simplify, Algebraic
open Core.Vars                      // predefined symbols a..z, A..Z, N, P, ...
open MathNet.Symbolics.Equations    // Equation, <=>, equationTrace, Op/Instr/Str

setLatex()   // render expressions as LaTeX; setInfix() for plain infix
```

When adding another NuGet package to a literate math script, prefer narrow aliases
or fully qualified names over broad `open` directives. The symbolic namespace is
deliberately dense (`T`, `N`, `P`, etc.), so an unrelated library can shadow a math
symbol and make indexing like `R[x[T], T]` resolve incorrectly. For example, use a
local alias for `FSharpx.Collections.PersistentVector` rather than
`open FSharpx.Collections` across the whole note.

### Expressions and symbols

Common symbols are predefined in `Core.Vars` (`a`–`z`, `A`–`Z`, `N`, `P`, …), so
you rarely need `symbol "x"`. Subscripts come from indexing: `p[1]` is `p_1`,
`x[i]` is `x_i`. Build expressions with ordinary operators; integer literals use
the `Q` suffix (e.g. `1Q`).

### The equation calculus

An `Equation` is a left/right pair you transform by acting on **both sides** at
once — exactly mirroring "do the same thing to both sides" on paper:

```fsharp
let eq = N <=> d * m + 1Q        // build N = d*m + 1
eq - d * m                       // subtract d*m from both sides
Equation.Apply Algebraic.expand eq      // apply a function to both sides
Equation.ApplyToRight Algebraic.expand eq   // ...or to just one side
```

Operators `+ - * /` and `Equation.Apply` / `ApplyToLeft` / `ApplyToRight` are the
primitive moves.

### Traced derivations

A trace records a starting expression (or equation) and a list of steps, and
renders the whole chain. Each step is `Str` (a comment), `Op f` (apply `f`), or
`Instr(f, "label")` (apply `f`, with a description):

```fsharp
// expression trace
[ Instr(Expression.fullSimplify, "multiply out") ]
|> expressionTrace (hold a * hold b)

// equation trace — for equations, wrap the move with Equation.Instr / Equation.TraceOp
[ Equation.Instr("subtract $d\\,m$ from both sides", fun e -> e - d * m) ]
|> equationTrace (N <=> d * m + 1Q)
```

You choose the move; the library performs the algebra and emits the step. This is
the core idiom for writing legible, checkable derivations.

### `hold` — keep things unevaluated

To display structure instead of an auto-computed answer (e.g. `2 · 15015` rather
than `30030`), wrap **one operand** in `hold`:

```fsharp
2I * hold q + 1Q     //  2 · 15015 + 1     (correct)
hold (2I * q)        //  evaluates the product first — wrong
```

`hold` is simplification-level sensitive: hold the factor you want frozen, not the
whole product. `Expression.fullSimplify` (or `Algebraic.expand`) later removes the
holds and computes.

### Self-verification

Because every step is a value, you can assert on results, so a script that runs to
completion has effectively checked itself:

```fsharp
let check label cond =
    if cond then printfn "  [ok] %s" label else failwithf "FAILED: %s" label
```

### Literate math discipline: code as exposition

When writing a literate note, especially a primer or tutorial, remember the
medium: **we are not writing application code. We are using code as math.** The
script is a thinking tool and an exposition tool at the same time. Its job is to
make the derivation readable, executable, and mechanically checked without
turning the page into a private implementation.

Interleaving prose and code is not the same as alternating paragraphs and code
blocks. Each medium has a teaching role:

- prose sets the question, names the reader's problem, and explains why the next
  object exists;
- visible code introduces mathematical objects, notation, or transformations
  that the reader should understand;
- rendered output is the worked mathematics, carrying the derivation forward;
- follow-up prose interprets what the transformation taught, instead of merely
  repeating the formula;
- hidden code supplies checks, scaffolding, rendering glue, or other trust
  machinery that should not distract from the lesson.

Choose notation by role. LaTeX is appropriate when the text is orienting the
reader to conventional mathematical notation, naming symbols, or giving a compact
statement the reader should recognize. But when a step is a derivation,
substitution, simplification, expectation, trace, or executable comparison that
the library can perform, prefer code and rendered output over hand-written
LaTeX. The rule is not "never write formulas"; it is "do not replace a
checkable mathematical move with inert prose math when code can serve."

Never use code backticks for singleton mathematical labels in prose. Write
symbols such as $p$, $q$, $J$, $R_\tau$, $\psi$, and $p^*$ in LaTeX. Reserve
backticks for actual code identifiers, literal syntax, function names, string
values, commands, and file paths.

For central derivations, "the formula appears on the page" is not enough. The
library should visibly carry the transformation, or the note should say that the
current vocabulary is insufficient and pause to choose an honest route. This is
especially important for the main theorem, trick, or conceptual conversion in a
note.

If a displayed trace or derivation does not actually perform the mathematical
move it claims to perform, stop. Do not patch around it with prose, static
equations, or hidden helper magic. Name the failure and discuss the next honest
route: a smaller worked example, a real semantic rewrite, or an ecosystem
improvement.

Substitutions should be rare and justified. They are appropriate when the
lesson really is "instantiate this definition here" or "plug in these concrete
values," but a growing chain of substitutions is usually a warning sign that
the derivation is being smuggled through by hand. Prefer a transform or rewrite
that names the mathematical move. If a trace only changes because hidden
substitutions keep swapping expressions in and out, the trace is probably not
teaching the transformation it claims to teach.

A useful review question for every block is: **what does this block teach that
the previous block did not?** If the answer is "only code organization," hide it.
If the answer is "the next mathematical move," show it. If the answer is "why
the move matters," write prose around it.

The usual tutorial rhythm is:

1. state the mathematical need;
2. show the symbolic object;
3. trace or transform it;
4. interpret the result;
5. if useful, show the same idea as a computation, tree, table, or program;
6. explain what that computational view adds.

Do not let either side dominate by default. Prose without symbolic work becomes
unsupported narration. Code without prose becomes implementation. The target is
a guided mathematical performance where prose, code, output, and checks each do
their own job.

This medium punishes merely plausible exposition. It is easy to write prose that
sounds mathematically right while the displayed derivation does not actually
perform the move. That is not the standard here. The derivation should be the
artifact: the trace, rewrite, or computation carries the mathematical step, and
the prose prepares the reader for it or interprets what it just showed.

For delicate derivations, slow down to one mathematical move at a time. Before
editing ahead, identify the current expression, the exact proposed transform,
and the expected next expression; after running the transform, inspect the actual
result. If the actual result is not the expected one, stop there. Do not bridge
the gap with confidence, prose, a whole-expression substitution, or a freshly
invented helper. The point is to make the derivation more inspectable than the
author's intuition.

When an LLM is helping, this discipline is mandatory rather than optional. The
LLM may be useful for strategy and naming, but its fluent sense of "where the
math is going" is not evidence that a step is valid. The tool trace is the thing
to trust. If the trace gets stuck, that is useful information: name the missing
rewrite or concept, then decide whether to add it deliberately, take a smaller
route, or ask for guidance.

If a paragraph sounds like it is answering a reviewer, a correction, or a
remembered objection, reshape it into ordinary exposition: establish the object
the reader has already seen, make the next need natural, then let the code
perform the step. Plausible narration is cheap; a visible, checkable derivation
is the point.

This is especially important for LLM-assisted authoring. An LLM can often get by
in ordinary code or draft prose because the surrounding compiler, reviewer, or
final artifact absorbs some rough edges. Literate mathematical exposition is less
forgiving. The balance between what to hide, what to show, what to derive, and
how to sequence the reader's understanding is itself part of the work. Do not
trust fluency as evidence that this balance is right. Inspect whether each visible
block teaches a mathematical idea, whether each hidden block is only scaffolding,
and whether the finished page reads as a coherent artifact rather than a record
of the conversation that produced it.

Write for the reader encountering the page in order, not for the conversation
that produced the page. A sentence that only makes sense as an answer to a review
comment is usually too abrupt in the finished tutorial. Convert it into reader
guidance: first establish what is shared, then name the distinction the reader
now needs.

The central naming rule:

> A visible `let` tells the reader: "this object is a mathematical concept worth
> naming."

So visible names should be used only for genuine notation or reusable
mathematical objects. Good notation scaffolding can still be hidden:

```fsharp
(*** hide ***)
let xu = V"xu"       // hidden scaffolding for a deliberate notation choice
```

Bad examples in a tutorial:

```fsharp
let runningCost = ...
let terminalCost = ...
let bellmanWeighted = ...
let expectedCostEquation = ...
let append term expr = expr + term
```

Those names may be convenient while programming, but they make the reader chase
aliases instead of seeing the formula. They also imply a conceptual hierarchy
that may not exist. If the expression is used once, write the expression where
the math happens.

There is an important nuance for repeated expressions. If a formula will recur
inside deeper equations, show it in full the first time and introduce a short
mathematical name for it:

```fsharp
G[Vars.tau]
<=> summation t 0Q (T - 1Q) R[[ x[t]; u[t]; x[t + 1Q]; t ]] + R[x[T], T]
```

Then use the shorter notation later:

```fsharp
C[x0, u[V"0:T-1"]]
<=> expectation (probcn "p" Vars.tau xu[0Q, T - 1Q]) G[Vars.tau]
```

This is different from inventing a helper just to save typing. The reader has
seen the formula, the symbol has a mathematical role, and the abbreviation now
reduces cognitive load instead of hiding the derivation.

There is a related idiom for small executable examples: inline one-use branching
when the branch is the local mathematical model being explained. For example, a
tiny controlled transition can live directly inside a computation expression,
because the reader should see "given this control, these next states can happen"
at the point where chance enters. By contrast, name repeated semantic quantities
such as stage cost, terminal cost, cost-to-go, or expected value when the name is
part of the mathematics and reduces load. In short: inline local mechanics that
clarify the flow; name durable concepts.

Prefer this:

```fsharp
C[x0, u[V"0:T-1"]]
<=> expectation (probcn "p" Vars.tau xu[0Q, T - 1Q])
        (summation t 0Q (T - 1Q) R[[ x[t]; u[t]; x[t + 1Q]; t ]] + R[x[T], T])
```

over a ladder of local implementation names. The code should read like the
derivation on the page.

#### When to extend the library vs. write a helper

Use the existing library vocabulary first. In particular, prefer indexing
notation (`x[t]`, `x[t + 1Q]`, `R[[x[t]; u[t]; y[i]; t]]`) over wrapper
functions like `JAt`, `RStep`, or `CAt`. The wrapper often hides the very
notation the reader is learning.

Before defining a helper, check whether the library already has the vocabulary.
Use fast local search first (`rg`, source browsing, small FSI smoke tests). If
the search is becoming nontrivial, stop and ask instead of quietly inventing a
local helper. The risk is not just duplication; it is accidentally teaching a
private dialect when the library already has a public one.

Apply the same discipline to renderer and toolchain work. If a requested visual,
trace, or page feature appears to require a fishing expedition, yak shaving, or
custom adapter, pause before doing it. Inspect the existing path just far enough
to state the concrete fit or gap, justify why the extra work is needed, and ask
whether to continue. Do not silently replace a library-shaped solution with a
bespoke side path just because it is possible.

DO NOT GO ON SIDE QUESTS.

Asking questions is good. A well-timed question is not a failure of autonomy; it
is how we keep the work pointed at the actual artifact. Never start a sidequest
before weighing it in discussion with the user.

The absolute worst failure mode is an unnecessary sidequest that avoids fixing
or naming a global issue. If the problem is that a shared library, renderer,
package, or build reference is stale or wrong, do not pile on local gymnastics to
route around it. Name the global issue and discuss the smallest honest fix.

You are probably about to go on a sidequest if:

- the work shifts from the requested document, derivation, or library behavior to
  build plumbing, package gymnastics, custom adapters, renderer rewrites, broad
  repository searches, or temporary infrastructure;
- the next step would create a workaround whose only purpose is to dodge a stale
  package, locked DLL, missing shared API, or mismatched renderer dependency;
- you need to touch a second repository, build output directory, global tool, or
  package feed to keep going;
- the phrase "just to make this one page work" would honestly describe the plan.

When you notice that edge, stop. State the blocking issue, explain the smallest
real fix, and ask whether to do it. Do not quietly choose the path yourself.

You are already in a sidequest if:

- every step creates a new prerequisite;
- the original document or proof has stopped improving;
- you are producing local workaround infrastructure rather than improving or
  updating the shared thing that actually owns the behavior;
- you would be embarrassed to summarize the last ten minutes as directly serving
  the user's request.

When already in one, stop immediately. Summarize what triggered it, identify any
partial changes, say what the real global issue is, and ask how to proceed. Do
not dig deeper to make the sidequest "worth it."

When the gap points at the surrounding Symbolics, Hansei, visualization, or
LiterateDocumenter ecosystem, stop and discuss it before expanding the document
locally. Nothing in the shared ecosystem is set in stone, so do not assume the
only available move is a local workaround. It is usually better to improve the
shared ecosystem than to hide brittle infrastructure inside one note. The
expected loop is: verify the gap, explain the smallest ecosystem change that
would make the math honest, ask for permission, then implement only after that
decision.

For graph visualization in particular, check the existing `Prelude`
infrastructure before writing local SVG or JavaScript. `Prelude.GraphVisualization`
already provides Dagre renderers, and its `dagre-template.txt` handles math labels
by converting `$...$`/`\(...\)` node and edge labels through KaTeX before Dagre
lays out the graph. In a literate note, prefer producing a real Prelude graph,
formatting symbolic weights with `LaTeX.format`, and returning the renderer output
through LiterateDocumenter `Types.Graph`.

Extend the library when the concept belongs to the general symbolic vocabulary
or follows an existing convention. For example, `Vars.tau` belongs beside the
other Greek-letter variables:

```fsharp
static member tau = Vars.letter "τ" "\\tau" |> V
```

Use a tutorial-local helper only when it is either:

- real mathematical notation introduced by the tutorial and reused meaningfully;
- hidden display/scaffolding needed to render the math cleanly;
- a candidate abstraction being tested before promotion into the library.

Do not write a helper merely to save a few characters. A helper like
`append term expr = expr + term` is bad pedagogy: it is not math, not reusable
notation, and not worth asking the reader to remember.

Some helpers reveal missing vocabulary. For example, "minimize this expression
over action `u_t`" is real control semantics, so a `minOver` helper may be
appropriate. If the existing renderer can only show `min(...)` and not
`\min_{u_t}(...)`, record that as a semantics/formatting-layer improvement
rather than hiding the idea behind a fake implementation name.

For the control-as-inference draft, `Fn` was checked before inventing more
notation. `Fn.fn "name" expr` builds a named function, and the raw
`FunctionN(Func, [head; expr])` form can structurally use a subscripted head.
However, the current renderer prints an indexed head as generic `fn(...)`, while
the string name `"min_{u_t}"` prints as `\operatorname{min_{u_t}}(...)`; neither
is the desired `\min_{u_t} (...)`. The string-name form can be an acceptable
hidden display compromise in a tutorial, because it is clearer for the reader
than plain `min(...)` plus extra prose. But it is still semantically weaker:
the minimization variable is hidden inside the printed name instead of preserved
as a structured indexed head. The durable fix belongs in the Visual/formatter
layer; see `C:\Users\cybernetic\source\repos\MathNet.Symbolic.Ext\request.txt`.

Trace steps should follow the same rule. If F# partial application already says
the move clearly, use it:

```fsharp
Instr(expectation (probcn "p" Vars.tau xu[0Q, T - 1Q]),
      "average under the controlled path distribution")

Instr(summation i 1Q n, "sum over possible next states")
Instr(minOver u[t], "choose the best action")
Instr(products t 0Q (T - 1Q), "multiply one-step dynamics along the path")
```

Reach for `fun expr -> ...` only when the operation is genuinely not expressible
as a clear named function or partial application.

#### Checks are for the author, not the lesson

Checks should be hidden author tooling. They are there to keep the writer and the
LLM honest while building the note. They are not part of the exposition.

Good check discipline:

- Put checks in `(*** hide ***)` cells.
- Check one claim at a time.
- It is fine for hidden checks to be repetitive or to introduce boring names
  like `expectedCostEquationCheck`; the reader will not see them.
- Do not contort the visible derivation to make checks easier.
- When building the final web page, disable or guard checks. They are for the
  construction pass, not the reader-facing artifact.

A useful pattern is to keep a hidden switch near the setup:

```fsharp
(*** hide ***)
let runChecks = true
let check label condition =
    if runChecks then
        if condition then printfn "  [ok] %s" label
        else failwithf "FAILED: %s" label
```

During development, set `runChecks = true` and run the `.fsx` directly. For the
final render, set it false or otherwise guard the check block so rendering does
not depend on author-only assertions.

#### Running local literate scripts

There is one practical FSI/reference trap when developing docs against local
library changes.

Using:

```fsharp
#r "nuget: Simple-Symbolics, <current-version>"
```

lets NuGet assemble the transitive dependency graph, but it may fail offline or
inside a network-restricted sandbox. It also will not include un-packaged local
changes.

Using a local DLL:

```fsharp
#r "../../bin/codexdebug/Simple-Symbolics.dll"
```

loads the local build, but FSI may not automatically load transitive references
such as `MathNet.Symbolic.Ext`, `MathNet.Numerics`, `MathNet.Numerics.FSharp`,
`IntSharpCore`, and `Prelude`. If direct `dotnet fsi doc.fsx` fails with missing
types or assemblies, run it through a small harness that references the cached
dependencies first and then `#load`s the doc.

The workaround used for the control-as-inference note was:

```powershell
dotnet build .\Simple-Symbolics\Simple-Symbolics.fsproj -v:minimal `
  /p:OutputPath=bin\codexdebug\ `
  /p:GeneratePackageOnBuild=false
```

This avoids the normal `bin\Debug\net8` output when that DLL is locked by an
existing `.NET Host` process, and it avoids the package copy target.

Then run an FSI harness like:

```fsharp
#r @"C:\Users\cybernetic\.nuget\packages\prelude\2.0.14\lib\net5.0\Prelude.dll"
#r @"C:\Users\cybernetic\.nuget\packages\mathnet.numerics\5.0.0\lib\net6.0\MathNet.Numerics.dll"
#r @"C:\Users\cybernetic\.nuget\packages\mathnet.numerics.fsharp\5.0.0\lib\net6.0\MathNet.Numerics.FSharp.dll"
#r @"C:\Users\cybernetic\.nuget\packages\intsharpcore\1.1.0\lib\netstandard2.0\IntSharpCore.dll"
#r @"C:\Users\cybernetic\.nuget\packages\mathnet.symbolic.ext\0.49.65\lib\net8.0\MathNet.Symbolic.Ext.dll"
#load @"C:\Users\cybernetic\source\repos\Simple-Symbolics\Simple-Symbolics\MathNotes\Control\control-as-inference.fsx"
```

A Release build of `commandline-calc` also contains the library and its
runtime dependencies. From the repository root, start `dotnet fsi` and load
the assemblies in this order:

```fsharp
#r "commandline-calc/bin/Release/net8.0/IntSharpCore.dll"
#r "commandline-calc/bin/Release/net8.0/Prelude.dll"
#r "commandline-calc/bin/Release/net8.0/MathNet.Numerics.dll"
#r "commandline-calc/bin/Release/net8.0/MathNet.Numerics.FSharp.dll"
#r "commandline-calc/bin/Release/net8.0/MathNet.Symbolic.Ext.dll"
#r "commandline-calc/bin/Release/net8.0/Simple-Symbolics.dll"
```

The symbolic library does not require a separate reference to `FSharp.Data.dll`.
The runtime copy of that DLL does not contain its type provider's design-time
assembly, so referencing it directly in FSI raises FS3031. A script that uses
`JsonProvider` can load the NuGet package before the local references instead:

```fsharp
#r "nuget: FSharp.Data, 6.4.0"
```

For the final rendered document, prefer the renderer's expected package/reference
setup and disable checks. For local authoring, prefer the local DLL plus harness
when you need new library changes.

### Rendering to a document

Scripts double as literate documents. Use FSharp.Formatting directives in comments:
`(** markdown **)` for prose, `(*** hide ***)` to run-but-not-show a cell, and
`(*** define-output:name ***)` / `(*** include-it:name ***)` to capture and place a
cell's value. Library values (`Expression`, `Equation`, `StepTrace`, and the
`(Equation * StepTrace)` a trace returns) render as math automatically.

Generate the HTML with the LiterateDocumenter tool:

```
LiterateDocumenter.exe path/to/doc.fsx --out out-dir --eval --toc
```

Use the compiled tool binary, not FSharp.Formatting directly. Directly hosting
FSharp.Formatting from `dotnet fsi` is a known headache: FSharp.Core and
FSharp.Compiler.Service versions can conflict, and the evaluator path may fail
even when the compiled tool works. The current local tool checkout is:

```text
C:\Users\cybernetic\source\repos\LiterateDocumenter
```

Usage tips live at:

```text
C:\Users\cybernetic\source\repos\LiterateDocumenter\usage-tips.txt
```

The compiled executable used locally is:

```text
C:\Users\cybernetic\source\repos\LiterateDocumenter\bin\Debug\net8.0\LiterateDocumenter.exe
```

If a Release build is present, prefer the corresponding `bin\Release\net8.0`
executable. The important rule is the same either way: run the compiled exe.

When the document needs new library API, stop and catch up the package/toolchain.
Do not pile on local DLL references to make one page render. The cleaner loop is:

1. bump the `Simple-Symbolics` package version;
2. build/package `Simple-Symbolics`;
3. update LiterateDocumenter to consume that package/version from the local feed;
4. rebuild the compiled documenter;
5. render the note with `#r "nuget: Simple-Symbolics, <version>"`.

That keeps the renderer, evaluator, and type transforms looking at the same
assembly identity. If the package/tool is stale, fix that first; otherwise every
literate note accumulates private reference gymnastics.

#### Streamlined package upgrade loop

When a literate note needs a new `Simple-Symbolics` feature, use this route
before trying local DLL gymnastics:

1. Update `Simple-Symbolics\Simple-Symbolics.fsproj`:
   - bump `<Version>...</Version>`;
   - make sure any dependency bump needed by the new feature is present.
2. Build/package `Simple-Symbolics` so the new package appears in the local feed
   at `C:\Users\cybernetic\Code\Packages`.
3. Update the note's hidden prelude:
   - keep `#i "nuget: C:\\Users\\cybernetic\\Code\\Packages"`;
   - set `#r "nuget: Simple-Symbolics, <same-version>"`.
4. Update
   `C:\Users\cybernetic\source\repos\LiterateDocumenter\LiterateDocumenter.fsproj`
   to the same `Simple-Symbolics` package version.
5. Rebuild `LiterateDocumenter`.
6. Render with the compiled exe, not direct FSharp.Formatting.
7. Verify the rendered HTML contains no `No value returned by any evaluator`.

The version must match in three places: the library project/package, the
literate note `#r`, and `LiterateDocumenter.fsproj`. If those differ, rendering
can fail in misleading ways even when evaluation succeeds.

Useful PowerShell shape:

```powershell
dotnet build .\Simple-Symbolics\Simple-Symbolics.fsproj -v:minimal

Push-Location 'C:\Users\cybernetic\source\repos\LiterateDocumenter'
dotnet build .\LiterateDocumenter.fsproj -v:minimal
Pop-Location

$env:NUGET_PACKAGES='C:\Users\cybernetic\.nuget\packages'
& 'C:\Users\cybernetic\source\repos\LiterateDocumenter\bin\Debug\net8.0\LiterateDocumenter.exe' `
  '.\Simple-Symbolics\MathNotes\Control\control-as-inference.fsx' `
  --out '.\Simple-Symbolics\MathNotes\Control\control-as-inference-out' `
  --eval --toc

Select-String `
  -Path '.\Simple-Symbolics\MathNotes\Control\control-as-inference-out\control-as-inference.html' `
  -Pattern 'No value returned by any evaluator'
```

Run this from the `Simple-Symbolics` checkout. If the final `Select-String`
prints nothing, the placeholder failure is gone.

#### The "No value returned" trap

First diagnostic rule: **check the `.eval.log` before changing the note.** If
the log contains an FSI error, fix that error first. If the log is clean but the
HTML shows a placeholder, treat it as a rendering/transform/capture problem, not
as evidence that the derivation failed.

If the rendered HTML shows:

```text
No value returned by any evaluator
```

but the `.eval.log` is clean or nearly empty, first suspect an assembly identity
mismatch, not a failed derivation. The snippet may have executed and returned an
`Expression`, `Equation`, or trace value, while `LiterateDocumenter` failed to
recognise the value because its type transforms were compiled against a different
`Simple-Symbolics` assembly.

Immediate checklist:

1. compare the note's `#r "nuget: Simple-Symbolics, X"` version with
   `LiterateDocumenter.fsproj`;
2. if they differ, update `LiterateDocumenter.fsproj` to the note's package
   version;
3. rebuild `LiterateDocumenter`;
4. rerender with the compiled exe;
5. only investigate literate directives or math code if the versions already
   match.

This exact failure happened in the control-as-inference note when the `.fsx`
referenced `Simple-Symbolics 0.9.7` but LiterateDocumenter was still built
against `0.9.5`. The eval log only contained `isNetCoreApp = true`; the page
showed "No value returned by any evaluator" because the renderer transforms
could not match the returned math value types.

In offline/sandboxed runs, the documenter's evaluator may run as a different
user and miss the normal NuGet cache. Point it at the real cache before invoking
the compiled exe:

```powershell
$env:NUGET_PACKAGES='C:\Users\cybernetic\.nuget\packages'
& 'C:\Users\cybernetic\source\repos\LiterateDocumenter\bin\Debug\net8.0\LiterateDocumenter.exe' `
  '.\Simple-Symbolics\MathNotes\Control\control-as-inference.fsx' `
  --out '.\Simple-Symbolics\MathNotes\Control\control-as-inference-out' `
  --eval --toc
```

That `$env:NUGET_PACKAGES = ...` assignment is temporary: it applies only to the
current PowerShell process and tools launched from it. That is the right default
while diagnosing a render. If this becomes standard on the machine, set it once
as a persistent user environment variable instead:

```powershell
[Environment]::SetEnvironmentVariable(
  'NUGET_PACKAGES',
  'C:\Users\cybernetic\.nuget\packages',
  'User'
)
```

New terminals and apps launched after that will inherit the setting.

If the package itself is only in the local feed, add the feed in the hidden
script prelude before the `#r`:

```fsharp
#i "nuget: C:\\Users\\cybernetic\\Code\\Packages"
#r "nuget: Simple-Symbolics, <current-version>"
```

#### Incremental build culture

Build literate notes early and often. A checked `.fsx` can still be a poor web
document if a hidden block leaks, a trace renders as plain text, a formula wraps
badly, or a reference mismatch turns math objects into raw F# values.

After each meaningful teaching slice, do a render pass and read the page as a
reader would. The loop should be:

1. write a small conceptual section;
2. run the script/checks in authoring mode;
3. render the document;
4. fix exposition, notation, and rendering before adding more theory.

This keeps the artifact honest in both senses: the math still executes, and the
page still teaches. It also prevents late rewrites where a long correct script
has to be reshaped into a readable tutorial all at once.

A few practical gotchas:

- **Version identity must match.** The renderer recognises library types by
  identity, so reference the *same* `Simple-Symbolics` version the tool was built
  against. A different/local build can render math cells as
  "No value returned by any evaluator" even when the eval log is clean.
- **List rendering.** `Expression`, `Equation`, `list<Expression>`, and
  `list<string * Expression>` render cleanly; plain F# lists truncate and
  `list<Equation>` does not line-break in the current renderer.
- **Run the compiled tool**, not the evaluator inside `dotnet fsi`.

---

## 7. A worked example: there are infinitely many primes

A complete, self-checking proof of Euclid's theorem — concrete witness, traced
lemmas, `hold`, and an induction whose algebra is discharged by the library — is in:

- Source: [Simple-Symbolics/Lab/infinitude-of-primes.fsx](Simple-Symbolics/Lab/infinitude-of-primes.fsx)
- Rendered: [Simple-Symbolics/Lab/primes-out/infinitude-of-primes.html](Simple-Symbolics/Lab/primes-out/infinitude-of-primes.html)

It is the clearest demonstration of the philosophy above: the logical structure is
supplied by the author, every algebraic step is performed and shown by the
library, and running the file *is* the proof.
