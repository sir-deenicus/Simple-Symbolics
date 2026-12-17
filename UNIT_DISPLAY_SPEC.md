# Structured unit display: implementation handoff

## Status and scope

Phase 1 is implemented and verified, including review fixes and prefix-name
compatibility. Phase 4 precision routing is implemented: ordinary descriptions
apply numsimplify once to the selected coefficient, including exact matches and
fallbacks; small SI prefixes are exact. The library build and focused precision
checks pass (Lab/unit-description-precision.fsx). Phase 1 display
snapshots have been updated and revalidated after the rounding changes.
Phase 3 structural selection is implemented. All registry candidates, the
canonical basis and any compatible preference are scored before rendering;
the final text-length tie-break uses exact infix coefficient and unit text.
Focused selection checks cover physical reconstruction, both format modes,
symbolic/zero/interval coefficients and policy independence
(Lab/unit-description-selection.fsx). Phase 2 is implemented in the compiled calculator (Eval.fs):
parsed units map to shared display bases, compound conversions render the
requested basis, and split conversions use shared unit labels. Explicit
conversions display decimal coefficients while preserving exact arithmetic.
Quantity parsing includes plural and parenthesized unit powers; split
conversions retain the full remainder in the final unit. The quantity modifiers
`:float` and `:eng` return a `FormattedQuantity` with the prepared coefficient and
notation. A retained or requested basis establishes the coefficient before
formatting. The result gives infix and LaTeX renderers the same coefficient and notation.

Read AGENTS.md and PHILOSOPHY_AND_GUIDE.md before implementation. Work in small
increments: implement one phase, verify it, and report before widening scope.
Do not change build infrastructure, publish packages, or modify the user's
notebook/REPL setup. Preserve unrelated working-tree changes.

Primary files:

- `Simple-Symbolics/Units.fs`: physical units, display metadata, arithmetic,
  conversion and automatic display selection.
- `mathlang-parsers/Types.fs` and `Eval.fs`: parser-side `UnitExpr`, `unitExprToUnits`,
  `scaledUnitLookUp`, `toCompoundUnits`, and `ExpressionChoice.PrettyPrint`.

Do not port changes into other parsers or evaluators as an incidental cleanup.
Do not change dimensional arithmetic or add affine units such as Celsius.

## Problems to solve

1. `AltUnit` is a string. Arithmetic concatenates it, losing grouping and scale
   information. A scalar multiplied on the left even modifies its text, while
   the equivalent right multiplication does not.
2. `simplifyUnitDescAux` currently uses a fresh symbolic placeholder followed by
   string replacement to format candidate unit expressions. This improves W/s,
   but is a temporary solution for compound labels.
3. Candidate selection uses formatted length, and `mostSimilarUnit` also prunes
   candidates by string length before returning them. Fixing only the final
   selection does not fix that earlier pruning.
4. Exact dimension matches call `Units.To`, which imposes separate rounding and
   bypasses the supplied `numsimplify` policy.
5. Forced compound conversion in calc prints a converted coefficient followed
   by `prettifyUnits asUnit`, which may print another coefficient and choose a
   different unit. For 7.5 m/s converted to km/hr, the result must be 27 km/hr.

## Central invariant

`Units.Quantity * Units.Unit` remains the physical meaning of a value. Display
metadata must never change it.

A display basis needs BOTH notation and the physical magnitude of ONE displayed
unit. A label alone is insufficient. Use the following conceptual model; exact
member names may follow local conventions, but retain these semantics:

```fsharp
type UnitDisplay =
    | One
    | Named of string
    | Product of UnitDisplay * UnitDisplay
    | Quotient of UnitDisplay * UnitDisplay
    | Power of UnitDisplay * int
    | Scaled of Expression * UnitDisplay

type UnitDisplayBasis =
    { Scale: Expression
      Dimension: Expression
      Notation: UnitDisplay }
```

Use qualified union cases to avoid collisions with existing Expression cases.
Do not store a `Units` instance inside its own display metadata: use the flat
record above to avoid recursive mutable object graphs.

`Scaled` represents an unnamed scaled unit when necessary, e.g. the unit
`(2*m)`. It is not how ordinary scalar multiplication of a quantity is recorded.
Its scale must also be represented in the enclosing basis's physical `Scale`;
it is notation, not a second arithmetic multiplier.

For a value `v` and a compatible display basis `b`:

```text
v.Unit = b.Dimension
display coefficient = v.Quantity / b.Scale
coefficient * b.Scale * b.Dimension = v.Quantity * v.Unit
```

Perform the equality check and conversion before rounding. Do not reconstruct
physical meaning by parsing a display string. Require a nonzero display scale;
if a scale is not known to be usable, fall back to a canonical basis rather than
divide by it. Built-in display bases should have exact positive numeric scales.

Example:

```text
km:    Scale=1000,      Dimension=meters,     Notation=Named "km"
hr:    Scale=3600,      Dimension=sec,        Notation=Named "hr"
km/hr: Scale=1000/3600, Dimension=meters/sec,
       Notation=Quotient(Named "km", Named "hr")
7.5 m/s displayed in that basis has coefficient 27.
```

## Phase 1: structured metadata and library rendering

Add an optional display basis to `Units` without removing its existing public
constructors, `AltUnit`, `DisplayWithAltUnit`, or `Units.To` signatures. Preserve
source compatibility; do not claim binary compatibility without verifying it.

Subsequent API cleanup: `Units.To` now returns `string option`. The obsolete
coefficient-length tuple field and `UnitDisplay.writtenLength` were removed;
callers that unpacked the tuple must consume the string directly.

Construction and naming:

- A basic named unit has scale 1 and its own dimension.
- Explicit naming of a nonzero unit definition snapshots that definition's
  current Quantity and Unit as its display basis. Thus naming `1000 * meter`
  as `km` creates a basis with scale 1000, not scale 1.
- Keep `setAlt` and the AltUnit setter as legacy adapters. An arbitrary supplied
  string is an opaque name; never guess that slashes or spaces in it are algebra.
  Empty labels clear the optional preference. Zero-valued objects cannot define
  a display basis; leave their preference absent.
- Migrate built-in compound definitions to compose structure explicitly. Do not
  leave strings such as `meter/sec^2` as supposedly structured compound units.
  Named derived units such as W and J remain atomic names.
- Existing setters mutate shared objects: `let hrs = hr |> setAlt "hrs"` aliases
  the same instance. Do not silently change public mutation semantics. Avoid
  creating new shared aliases whose renaming unexpectedly changes earlier bases;
  derived basis records must be immutable snapshots.

Arithmetic metadata rules (physical arithmetic stays unchanged):

| Operation | Preferred display basis |
| --- | --- |
| scalar times unit, either order | Preserve the operand's basis; change only the physical Quantity |
| unit divided by scalar | Preserve basis |
| unit times unit | Multiply basis scales and dimensions; compose Product notation |
| unit divided by unit | Divide basis scales and dimensions; compose Quotient notation |
| scalar divided by unit | Reciprocal basis; scalar belongs to the coefficient |
| integer power | Raise scale/dimension and compose Power notation |
| addition/subtraction of compatible dimensions | Keep left basis; convert the total coefficient on rendering |
| negation/absolute value | Preserve basis |
| noninteger/symbolic powers and square roots | Preserve physical computation; omit preference and use canonical fallback for this increment |

For a missing preference, construct a canonical basis with scale 1 from the
physical dimension expression when representable. Do not use the operand's
Quantity as its unit scale. If that expression cannot be represented by the
display grammar, retain the existing safe base-dimension fallback.

Normalize obvious display identities: products with One, division by One,
powers 0 and 1. Equal named factors may cancel within an already valid composed
basis. Do not infer physical equivalence from two strings having the same name.

Rendering:

- One shared recursive renderer owns infix and LaTeX unit notation. Reuse
  existing formatting utilities for coefficients and atomic symbols; do not
  implement a second numeric formatter or stringify and reparse unit algebra.
- Infix rendering must be precedence-aware: `W/(m*s)`, `(m/s)^2`, and
  `m/(s/kg)` must preserve the tree's meaning.
- LaTeX uses fractions, grouped exponents and multiplication commands, not raw
  `*` glued between fragments. Handle custom names as atomic text/symbols with
  the existing escaping conventions.
- A quantity formatter takes an exact coefficient plus a display basis. Keep
  sums and intervals grouped before attaching a unit. Quantity output always
  includes the coefficient, even when it is 1: Units.To(km, km) prints 1.0 km.
  Only the unit-label renderer omits coefficients. A dimensionless quantity of
  1 must print 1 (with the selected numeric formatting policy).
- Replace the placeholder/string-replacement path in `simplifyUnitDescAux` with
  structured candidate notation. Preserve description suppression.
- `DisplayWithAltUnit=true` must convert the coefficient into the preferred
  basis, not just attach the label to the stored base coefficient.
- Route `Units.To(a,b)` through a basis representing exactly one `b`, even when
  `b` is an unnamed scaled quantity. If its preference instead represents a
  different magnitude, compose a Scaled label for that target. Do not print the
  coefficient for one magnitude beside the label for another.

Audit built-in scale definitions affected by the removal of implicit prefix
string concatenation. Register names explicitly; ordinary `2 * meter` must not
create a unit named `2meter`. Stop and report any external compatibility gap
instead of rewriting downstream repositories.

Compatibility clarification: recognized prefix names must remain available when
a scaled quantity is used as a conversion target. `mega * bytes` must display as
megabytes, `giga * flops` as gigaflop/sec, and `kilo * W * hr` as kW*hr. Validate
the recognized notation's complete physical scale AND dimension before naming
it; a custom 16-bit unit called bytes must not become conventional megabytes.
For compounds, prefix one eligible numerator factor. Do not prefix denominator
factors or factors under powers without accounting for their effect on scale.
Unknown definitions retain explicit scaled notation. Keep the existing callers
in Lab/experiments.fsx unchanged and use their patterns as regression cases.

## Phase 2: calc integration

Keep the parser's `UnitExpr` AST. Translate it into the shared library basis;
do not replace the parser grammar or introduce a parallel formatting framework.

- Use existing lookup tables for known scale names (km, hr, cm, bytes, etc.).
  Choose deterministic canonical labels when multiple aliases exist.
- An unknown Scale retains its multiplier via structured Scaled notation; never
  drop it and print only the underlying basic unit name.
- ForcedUnitExpression computes the coefficient in the requested basis and
  renders that basis directly. Do not call an automatic quantity formatter to
  obtain a unit label.
- Use the same unit renderer for `toCompoundUnits` labels. Preserve its existing
  decomposition semantics; unrelated debug output cleanup is not this task.
- Retain existing currency-specific presentation and compatibility checks.
  Do not require live exchange-rate downloads to test the physical-unit cases.

Explicit target units take priority over any automatic selection policy.

## Phase 3: candidate selection

Keep the existing finite candidate family; do not implement a combinatorial
search over arbitrary named-unit products. Include the canonical representation
and, if compatible, the preferred display basis. Do not prune by label length
before scoring.

Choose a deterministic lexicographic score for automatic selection:

1. Number of residual base-unit factors outside the named basis, after symbolic
   cancellation. Count distinct nonzero factors.
2. Sum of absolute exponents of those residual factors. This distinguishes sec
   from sec^4, unlike tree size alone.
3. Number of factors/operators in the complete display tree, treating a Named
   derived unit such as W as one atom.
4. Whether the absolute, nonzero numeric coefficient lies outside [1,1000).
   Within that range prefer the smaller magnitude. Outside it prefer the
   smaller multiplicative distance to the range: 1/magnitude below 1,
   magnitude/1000 at or above 1000. Compare exact rational coefficients without
   rounding; finite float coefficients are compared as their represented values.
   This is only a tie-breaker for scale variants, not a reason to choose a more
   complicated dimension expression. Give symbolic/zero coefficients a neutral
   value instead of forcing them to floating point.
5. Canonical infix display length, then original registry order for stability.

For a preferred or canonical representation, score its visible base-unit atoms
as residual factors too. Do not give every preferred basis a fictitious zero
residual score. Exact named dimension matches naturally have zero residuals.
Compound registered notation must be scored by its actual structure.

Use the same score in infix and LaTeX modes. Descriptions and numeric rounding
must not drive the mathematical representation choice. Test that `m/(s*kg)`
does not turn into `meters^3/(sec^4*W)` solely because that text is shorter.

If the score conflicts with a concrete acceptance example, report the conflict
and propose the smallest adjustment; do not grow a heuristic search engine.

## Phase 4: precision policy

- Conversion and candidate generation use exact Expressions throughout.
- Render-only rounding happens once, after choosing the basis and computing the
  coefficient. Never round physical Quantity or a display basis's Scale.
- Every ordinary-unit path through `simplifyUnitDescAux` must honor numsimplify,
  including exact matches and base-unit fallback. Do not call `Units.To` or
  `ToString` internally if they apply an independent rounding policy.
- Keep public wrappers' existing defaults unless explicitly changed. A shared
  internal renderer may accept the numeric policy; `Units.To` can keep its
  legacy default while simplifyUnitDescAux supplies its own.
- Preserve interval handling: format endpoints through the selected numeric
  policy and keep interval grouping; do not cast an interval to a scalar float.
- Keep currency/English-number presentation as an explicit existing exception
  in this increment; document it rather than changing monetary behavior here.
- Define exact decimal SI scales as rational Expressions (e.g. milli=1/1000).
  Audit affected built-ins only. Do not pretend arbitrary float inputs or
  measured constants are exact; avoid a repository-wide numeric rewrite.

## Acceptance checks

Add focused executable checks using the repository's existing test conventions.
Do not add a testing framework. Assert physical invariants separately from
display snapshots, so a pretty string cannot hide a wrong scale. Use exact
`15Q/2Q` for exact-conversion assertions and separately exercise calculator 7.5.

Required examples:

| Case | Required result/meaning |
| --- | --- |
| W/sec | W/sec (or W/s), with a proper LaTeX fraction |
| 2*W/sec | Coefficient 2, not 1; correct grouping |
| (a+b)*W/sec | Sum remains grouped |
| W/(meter*sec) | Both denominator factors remain in denominator |
| (meter/sec)^2 | Power applies to the whole quotient |
| meter/(sec/kg) | Equivalent to meter*kg/sec, not meter/(sec*kg) |
| 2*km and km*2 | Same physical value and preferred display coefficient 2 |
| km + 500*meter, displayed in km | 3/2 km before rounding |
| km/meter | Dimensionless physical value 1000; may display 1 km/m if preference retained |
| 1 and 0 dimensionless | Nonempty numeric output |
| quantity with custom widget unit | Safe atomic name/fallback, no invented known dimension |
| unitlabel0/unitlabel01 symbols in coefficient | Survive unchanged; no placeholder replacement remains |
| explicit 7.5 m/s to km/hr | 27 km/hr; no second coefficient |
| long-spelling equivalent conversion | Same as abbreviated conversion |
| mismatched conversion, e.g. m to kg | Existing failure behavior preserved |
| explicit conversion to unnamed 2*m | Coefficient counts units of 2*m; label retains the 2 |
| m/(s*kg), automatic | No W-based high-power rewrite just to shorten text |
| numsimplify=id with exact rational quantity | No automatic float conversion or decimal rounding |
| numsimplify supplied on exact named match | Selected policy is applied, not Units.To's default |
| interval coefficient | Endpoints and grouping preserved |

For every selected basis, verify coefficient * basis.Scale equals the original
Quantity before rounding and basis.Dimension equals original Unit. Test both
infix and LaTeX and verify they choose the same physical basis. Restore global
format mode after checks. Exercise existing constructors, setAlt, Units.To and
DisplayWithAltUnit to establish source compatibility.

## Build and completion boundaries

An existing isolated build command used in this checkout is:

```powershell
dotnet build Simple-Symbolics/Simple-Symbolics.fsproj --no-restore -p:GeneratePackageOnBuild=false -p:OutputPath=bin/factor-check/ -v:quiet
```

Use it only if still appropriate for the checkout. The normal output DLL may be
held by the user's REPL; do not kill that process. The project contains a World
Bank type provider that can require network access. Follow environment approval
rules on a network failure; do not replace providers or change package plumbing.
The calculator script contains notebook loads, network initialization and
intentional failing examples: do not treat running the whole file as a clean
test suite, or rewrite its prelude just to obtain one.

After each phase report files changed, concrete before/after examples, checks
run, and remaining phases. Do not claim all unit-display problems are fixed
after Phase 1. If shared renderer or compatibility work exceeds the phase,
describe the gap and discuss it before expanding scope.
