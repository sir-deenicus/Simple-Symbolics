// Structural unit-selection checks; build bin/factor-check first.
#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.88"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "nuget: FSharp.Data, 6.4.0"
#r "../bin/factor-check/Simple-Symbolics.dll"
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.Units
open MathNet.Symbolics.Utils

let check name expected actual =
    if actual <> expected then failwithf "%s: expected %A, got %A" name expected actual

// Capture the coefficient before rounding and check its physical meaning separately
// from the rendered notation. The same expected basis must win in both formats.
let selection name (value: Units) (target: Units) =
    let basis = Units.BasisOfOne target |> Option.get
    check (name + " dimension") value.Unit basis.Dimension
    let expected = Expression.simplify (value.Quantity / basis.Scale)
    for latex in [false; true] do
        if latex then setLatex() else setInfix()
        let mutable calls = 0
        let policy c =
            calls <- calls + 1
            check (name + " exact coefficient") expected c
            check (name + " reconstruction") value.Quantity (Expression.simplify (c * basis.Scale))
            symbol "result"
        let actual = simplifyUnitDescAux true policy value
        check (name + " policy called once") 1 calls
        let expectedText = UnitDisplay.formatQuantity (fun _ -> symbol "result", fmt (symbol "result")) expected basis.Notation
        check (name + " notation") expectedText actual
        check (name + " exact rendering")
            (UnitDisplay.formatQuantity (fun c -> c, fmt c) expected basis.Notation)
            (simplifyUnitDescAux true id value)

let savedFormat = expressionFormat
try
    check "all candidates survive" (2 * units.Length) (mostSimilarUnit meter).Length
    selection "W/sec" (2*W/sec) (W/sec)
    selection "no high-power derived rewrite" (meter/(sec*kg)) (meter/(sec*gram))
    selection "exact rational scale choice" ((1Q/3Q)*meter) cm
    selection "kilometre scale" (2000*meter) km
    selection "negative scale" (-2000*meter) km
    selection "weeks beat hours" (1000000*sec) weeks
    selection "negative weeks beat hours" (-1000000*sec) weeks
    selection "float weeks beat hours" (1000000.0*sec) weeks
    selection "below available scales" ((1Q/1000000Q)*meter) mm
    selection "above available scales" (10000000*meter) km
    selection "range upper boundary" (1000*meter) km
    selection "symbolic coefficient" (symbol "a" * meter) meter
    selection "zero coefficient" (0*meter) mm
    selection "work" (2*teraflops*hr) (peta*flop |> withAlt "petaflop")
    selection "rate" (5*teraflops) teraflops
    selection "unknown dimension" (Units(3Q,symbol "widget")) (Units(1Q,symbol "widget"))
    selection "dimensionless" (km/meter) unitless
    selection "preferred W/hour" (W/hr) (W/hr)
    selection "preferred cannot hide base factors" ((meter/sec)**2) (J/gram)
    let interval = Interval(1Q/3Q,2Q/3Q)
    selection "interval remains an interval" (Units(interval,symbol "widget")) (Units(1Q,symbol "widget"))
    setInfix()
    check "description" "2 W/sec (Inverse Time * Power)" (simplifyUnitDescAux false id (2*W/sec))
    printfn "unit selection checks passed"
finally
    if savedFormat = LatexFormat then setLatex() else setInfix()
