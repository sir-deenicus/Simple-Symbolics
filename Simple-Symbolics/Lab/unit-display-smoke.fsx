// Smoke tests for structured unit display in Units.fs (UNIT_DISPLAY_SPEC.md, phase 1).
// Physical invariants are checked separately from display strings.
// Build to the isolated output first, then run from the Simple-Symbolics project directory:
// dotnet build Simple-Symbolics.fsproj --no-restore -p:GeneratePackageOnBuild=false -p:OutputPath=bin/factor-check/ -v:quiet
// dotnet fsi Lab/unit-display-smoke.fsx

#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.72"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "nuget: FSharp.Data, 6.4.0"
#r "../bin/factor-check/Simple-Symbolics.dll"

open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.Utils
open MathNet.Symbolics.Core
open MathNet.Symbolics.Units

let check label expected actual =
    if actual <> expected then
        failwithf "%s: expected %A, got %A" label expected actual

let a, b = symbol "a", symbol "b"

/// The preferred basis of v, after checking coefficient * Scale = Quantity and Dimension = Unit.
let basisOf label (v : Units) =
    match v.DisplayBasis with
    | None -> failwithf "%s: no display basis" label
    | Some basis ->
        check (label + ": dimension") v.Unit basis.Dimension
        let coefficient = UnitDisplayBasis.coefficient basis v.Quantity
        check (label + ": coefficient * scale") v.Quantity (Expression.simplify (coefficient * basis.Scale))
        basis

let coefficientOf label v =
    let basis = basisOf label v
    UnitDisplayBasis.coefficient basis v.Quantity

let infix notation = UnitDisplay.format false notation
let latex notation = UnitDisplay.format true notation

let named = UnitDisplay.Named

try
    setInfix ()

    // Naming snapshots the definition's magnitude.
    check "km basis" { Scale = 1000Q; Dimension = meter.Unit; Notation = named "km" } (basisOf "km" km)
    check "hr basis" { Scale = 3600Q; Dimension = sec.Unit; Notation = named "hr" } (basisOf "hr" hr)

    // Plural and singular built-ins are separate objects: naming hrs leaves hr alone.
    check "hr name" "hr" hr.AltUnit
    check "hrs name" "hrs" hrs.AltUnit
    check "days name" "days" days.AltUnit
    check "day name" "day" day.AltUnit

    // km/hr composes scale, dimension and notation.
    let kmPerHr = basisOf "km/hr" (km / hr)
    check "km/hr scale" (1000Q / 3600Q) kmPerHr.Scale
    check "km/hr dimension" (meter.Unit / sec.Unit) kmPerHr.Dimension
    check "km/hr notation" (UnitDisplay.Quotient(named "km", named "hr")) kmPerHr.Notation
    check "15/2 m/s in km/hr" 27Q (UnitDisplayBasis.coefficient kmPerHr ((15Q / 2Q) * meter / sec).Quantity)

    // Scalar multiplication on either side changes only the Quantity.
    check "2*km = km*2 physically" (2 * km).Quantity (km * 2).Quantity
    check "2*km basis = km*2 basis" (basisOf "2*km" (2 * km)) (basisOf "km*2" (km * 2))
    check "2*km coefficient" 2Q (coefficientOf "2*km" (2 * km))
    check "2*meter is not named 2meter" "(2*meter)" (2 * meter).AltUnit

    // Addition keeps the left basis; the total converts exactly.
    check "km + 500 meter coefficient" (3Q / 2Q) (coefficientOf "km + 500 meter" (km + 500 * meter))

    // km/meter is the dimensionless 1000 that displays as 1 km/meter.
    check "km/meter unit" 1Q (km / meter).Unit
    check "km/meter quantity" 1000Q (km / meter).Quantity
    check "km/meter coefficient" 1Q (coefficientOf "km/meter" (km / meter))

    // meter/(sec/kg) is meter*kg/sec, and its notation keeps that meaning.
    let mPerSecPerKg = meter / (sec / kg)
    check "meter/(sec/kg) physical" (meter * kg / sec).Quantity mPerSecPerKg.Quantity
    check "meter/(sec/kg) unit" (meter * kg / sec).Unit mPerSecPerKg.Unit
    check "meter/(sec/kg) infix" "meter/(sec/kg)" mPerSecPerKg.AltUnit

    // Precedence-aware rendering.
    check "W/sec infix" "W/sec" (infix (basisOf "W/sec" (W / sec)).Notation)
    check "W/sec latex" "\\frac{W}{{sec}}" (latex (basisOf "W/sec" (W / sec)).Notation)
    check "W/(meter*sec) infix" "W/(meter*sec)" (W / (meter * sec)).AltUnit
    check "W/(meter*sec) latex" "\\frac{W}{{meter} \\cdot {sec}}" (latex (basisOf "W/(meter*sec)" (W / (meter * sec))).Notation)
    check "(meter/sec)^2 infix" "(meter/sec)^2" ((meter / sec) ** 2).AltUnit
    check "(meter/sec)^2 latex" "\\left(\\frac{{meter}}{{sec}}\\right)^{2}" (latex (basisOf "(meter/sec)^2" ((meter / sec) ** 2)).Notation)
    check "(meter/sec)^2Q keeps its basis" "(meter/sec)^2" ((meter / sec) ** 2Q).AltUnit
    check "hand-built m/(s/kg)" "m/(s/kg)" (infix (UnitDisplay.Quotient(named "m", UnitDisplay.Quotient(named "s", named "kg"))))
    check "hand-built (m/s)*kg" "(m/s)*kg" (infix (UnitDisplay.Product(UnitDisplay.Quotient(named "m", named "s"), named "kg")))
    check "opaque name in a power" "(metric ton)^2" (infix (UnitDisplay.Power(named "metric ton", 2)))
    check "opaque name in latex" "\\text{metric ton}^{2}" (latex (UnitDisplay.Power(named "metric ton", 2)))
    check "scaled sum infix" "((a + b)*m)" (infix (UnitDisplay.Scaled(a + b, named "m")))
    check "scaled sum latex" "\\left(\\left(a + b\\right) \\cdot m\\right)" (latex (UnitDisplay.Scaled(a + b, named "m")))
    check "scaled sum over a quotient" "((a + b)*m/s)" (infix (UnitDisplay.Scaled(a + b, UnitDisplay.Quotient(named "m", named "s"))))
    check "negative power becomes a quotient" "meters^3/(kg*sec^2)"
        (infix (UnitDisplay.mul (UnitDisplay.pow (named "meters") 3)
                    (UnitDisplay.mul (UnitDisplay.pow (named "kg") -1) (UnitDisplay.pow (named "sec") -2))))

    // Quantity formatting: exact coefficient beside a basis.
    let exact c = c, fmt c
    let perSec = UnitDisplay.Quotient(named "W", named "sec")
    check "2 W/sec" "2 W/sec" (UnitDisplay.formatQuantity exact 2Q perSec)
    check "(a+b) W/sec" "(a + b) W/sec" (UnitDisplay.formatQuantity exact (a + b) perSec)
    check "1 W/sec retains coefficient" "1 W/sec" (UnitDisplay.formatQuantity exact 1Q perSec)
    check "unit label has no coefficient" "W/sec" (infix perSec)
    check "15/2 grouped" "(15/2) W/sec" (UnitDisplay.formatQuantity exact (15Q / 2Q) perSec)
    check "dimensionless 1" "1" (UnitDisplay.formatQuantity exact 1Q UnitDisplay.One)
    check "dimensionless 0" "0" (UnitDisplay.formatQuantity exact 0Q UnitDisplay.One)
    check "opaque name beside a coefficient" "2 (m/s x)" (UnitDisplay.formatQuantity exact 2Q (named "m/s x"))
    check "atomic name beside a coefficient" "2 km" (UnitDisplay.formatQuantity exact 2Q (named "km"))
    let opaque = Units(1Q, meter.Unit, "m/s x") * 2
    opaque.DisplayWithAltUnit <- true
    check "opaque name in ToString" "2 (m/s x)" (opaque.ToString())
    setLatex ()
    check "(a+b) W/sec latex" "\\left(a + b\\right) \\; \\frac{W}{{sec}}" (UnitDisplay.formatQuantity exact (a + b) perSec)
    setInfix ()

    // simplifyUnitDesc renders candidates structurally.
    let describe = simplifyUnitDescAux true (Rational.simplifyNumbers 3)
    check "describe W/sec" "1 W/sec" (describe (W / sec))
    check "describe 2*W/sec" "2 W/sec" (describe (2 * W / sec))
    check "describe (a+b)*W/sec" "(a + b) W/sec" (describe ((a + b) * W / sec))
    check "describe W/sec with description" "1 W/sec (Inverse Time * Power)" (simplifyUnitDesc (W / sec))
    setLatex ()
    check "describe 2*W/sec latex" "2 \\; \\frac{W}{{sec}}" (describe (2 * W / sec))
    setInfix ()
    check "describe dimensionless 1" "1" (describe (Units(1Q, 1Q)))
    check "describe dimensionless 0" "0" (describe (Units(0Q, 1Q)))
    check "describe km/meter" "1000" (describe (km / meter))
    check "describe custom widget" "3 widget" (describe (Units(3Q, symbol "widget")))
    let labelled = describe (Units(symbol "unitlabel0" * 1000Q, (W / sec).Unit))
    check "unitlabel0 coefficient survives" "unitlabel0 W/sec" labelled
    let labelled01 = describe (Units(symbol "unitlabel01" * 1000Q, (W / sec).Unit))
    check "unitlabel01 coefficient survives" "unitlabel01 W/sec" labelled01

    // Units.To counts exactly one target unit, named or not.
    check "To km in km retains one" (Some("1 km", 3)) (Units.To(km, km))
    check "describe km retains one" "1 km (length)" (simplifyUnitDesc km)
    check "To 15/2 m/s km/hr" (Some("27 km/hr", 4)) (Units.To((15Q / 2Q) * meter / sec, km / hr))
    check "To 4 m in 2 m" (Some("2 (2*meter)", 3)) (Units.To(4 * meter, 2 * meter))
    check "To m kg" None (Units.To(meter, kg))
    // A recognized prefix on a prefixable named unit gets its conventional name.
    check "BasisOfOne mega*bytes" (Some { Scale = 8_000_000Q; Dimension = bits.Unit; Notation = named "megabytes" })
        (Units.BasisOfOne(mega * bytes))
    check "To kilo*bytes" (Some("5 kilobytes", 3)) (Units.To(5 * kilo * bytes, kilo * bytes))
    check "To mega*bytes" (Some("5 megabytes", 3)) (Units.To(5 * mega * bytes, mega * bytes))
    check "To giga*bytes" (Some("5 gigabytes", 3)) (Units.To(5 * giga * bytes, giga * bytes))
    check "To 2 megabytes in bytes" (Some("2,000,000 bytes", 11)) (Units.To(2 * mega * bytes, bytes))
    // Anything else keeps the scaled label.
    check "no kilokg" "(1000*kg)" (kilo * kg).AltUnit
    check "prefix on a compound numerator" "megaflop/sec" (mega * flops).AltUnit
    check "existing flops conversion" (Some("1,000 gigaflop/sec", 7))
        (Units.To(tera * flops, giga * flops))
    check "existing power-time conversion" (Some("10 kW*hr", 4))
        (Units.To(10 * kilo * W * hr, kilo * W * hr))
    check "prefix preserves denominator powers" "kW/meter^2" (kilo * W / meter ** 2).AltUnit
    check "prefix can use second product factor" "hr*kW" (kilo * hr * W).AltUnit
    check "do not prefix a denominator" "(1000*sec/flop)" (kilo * sec / flop).AltUnit
    check "do not change a powered factor's scale" "(1000*meter^2)" (kilo * meter ** 2).AltUnit
    let falseBytes = Units(16Q, bits.Unit, "bytes")
    check "no conventional prefix for the wrong scale" "(1000000*bytes)" (mega * falseBytes).AltUnit
    check "wrong scale in a compound" "(1000000*bytes/sec)" (mega * falseBytes / sec).AltUnit
    check "unknown denominator stays explicit" "(1000000*bytes/widget)" (mega * bytes / Units("widget")).AltUnit
    for target in [kilo * bytes; mega * bytes; giga * flops; kilo * W * hr; kilo * W / meter ** 2] do
        let basis = Units.BasisOfOne target |> Option.get
        check "target basis scale" target.Quantity basis.Scale
        check "target basis dimension" target.Unit basis.Dimension
        check "target conversion invariant" (5 * target).Quantity
            (Expression.simplify (UnitDisplayBasis.coefficient basis (5 * target).Quantity * basis.Scale))
    setLatex ()
    check "prefixed compound LaTeX" "\\frac{{gigaflop}}{{sec}}"
        (latex (Units.BasisOfOne(giga * flops) |> Option.get).Notation)
    setInfix ()
    check "no prefix on a same-named unit of another dimension" "(1000000*bytes)"
        (mega * Units(1Q, symbol "widget", "bytes")).AltUnit
    check "no prefix on a non-SI multiple" "(3*bytes)" (3 * bytes).AltUnit
    // AltUnit describes one of any value; To still rejects targets it cannot divide by.
    check "symbolic label" "(a*km)" (a * km).AltUnit
    check "symbolic sum label" "((a + b)*km)" ((a + b) * km).AltUnit
    check "zero label" "(0*km)" (0 * km).AltUnit
    // A float definition divides by its own float scale to 1.0, which is still one unit.
    check "float-defined years label" "years" years.AltUnit
    check "float-defined mile label" "mile" mile.AltUnit
    check "BasisOfOne a symbolic value" None (Units.BasisOfOne(a * km))
    check "BasisOfOne a zero value" None (Units.BasisOfOne(0 * km))
    check "To a zero target" None (Units.To(5 * meter, 0 * meter))
    check "To a symbolic target" None (Units.To(5 * meter, a * meter))
    check "To a symbolic km target" None (Units.To(5 * km, a * km))
    check "To a symbolic sum km target" None (Units.To(5 * km, (a + b) * km))
    check "To a zero km target" None (Units.To(5 * km, 0 * km))
    setLatex ()
    check "To latex" (Some("27 \\; \\frac{{km}}{{hr}}", 4)) (Units.To((15Q / 2Q) * meter / sec, km / hr))
    check "To latex retains one" (Some("1 \\; {km}", 3)) (Units.To(km, km))
    setInfix ()

    // Sub-unit prefixes are exact rationals, not binary-float approximations.
    check "milli is exactly 1/1000" (1Q / 1000Q) milli
    check "pico is exactly 1/10^12" (1Q / 10Q ** 12) pico
    check "meter in mm is exactly 1000" 1000Q (UnitDisplayBasis.coefficient (basisOf "mm" mm) meter.Quantity)
    check "milli*sec label" "(1/1000*sec)" (milli * sec).AltUnit

    // DisplayWithAltUnit converts the coefficient into the preferred basis.
    let twoKm = 2 * km
    twoKm.DisplayWithAltUnit <- true
    check "DisplayWithAltUnit 2 km" "2 km" (twoKm.ToString())
    check "ToString without the flag" "2,000 meters" ((2 * km).ToString())

    // Legacy constructors and setters.
    check "Units(name)" "widget" (Units("widget").AltUnit)
    check "Units(name, alt)" "wd" (Units("widget", "wd").AltUnit)
    check "Units(q, u, alt) snapshots q" (Some { Scale = 1000Q; Dimension = meter.Unit; Notation = named "kk" })
        (Units(1000Q, meter.Unit, "kk").DisplayBasis)
    check "Units(q, u, alt, true)" "1 kk" (Units(1000Q, meter.Unit, "kk", true).ToString())
    check "Units(q, u) has no preference" None (Units(5Q, meter.Unit).DisplayBasis)
    check "opaque name is not parsed" (Some(named "m/s x")) (Units(2Q, meter.Unit, "m/s x").DisplayBasis |> Option.map (fun b -> b.Notation))
    check "zero cannot define a basis" None (Units(0Q, meter.Unit) |> setAlt "none").DisplayBasis
    check "empty name clears" None (Units(1Q, meter.Unit, "x") |> setAlt "").DisplayBasis
    let mutated = Units(5Q, meter.Unit)
    check "setAlt still mutates" true (obj.ReferenceEquals(mutated, mutated |> setAlt "five"))
    check "withAlt copies" false (obj.ReferenceEquals(hr, withAlt "hour" hr))
    check "integrateWith composes W*sec" "W*sec" (integrateWith id sec W).AltUnit

    // Reciprocal composes the reciprocal basis, as 1Q / km does.
    check "Reciprocal quantity" (1Q / km).Quantity (km.Reciprocal km).Quantity
    check "Reciprocal basis" (basisOf "1/km" (1Q / km)) (basisOf "km.Reciprocal km" (km.Reciprocal km))
    check "Reciprocal label" "1/km" (km.Reciprocal km).AltUnit

    // Amounts of compute: prefixed names that do not read as speeds.
    check "teraflop amount" "teraflop" terafloatops.AltUnit
    check "exaflop amount" "exaflop" exafloatops.AltUnit
    check "teraop amount" "teraop" teraops.AltUnit
    check "exaop amount" "exaop" exaops.AltUnit
    check "speed times time is an amount" "7.2 petaflop (computation)" (simplifyUnitDesc (2 * teraflops * hr))
    check "amount over speed is a time" "1.653 weeks (Time)" (simplifyUnitDesc (exa * flop / teraflops))

    // One op counts as one flop.
    check "op and flop share a dimension" flop.Unit ops.Unit
    check "teraop in teraflop" (Some("5 teraflop", 3)) (Units.To(5 * teraops, terafloatops))
    check "op speed in flop speed" (Some("1 flop/sec", 3)) (Units.To(opspersec, flops))
    check "op speed adds to flop speed" 2Q (opspersec + flops).Quantity
    check "opspersec unit" (ops / sec).Unit opspersec.Unit
    check "opspersec quantity" 1Q opspersec.Quantity
    check "ops / sec converts to opspersec" (Some("5 op/sec", 3)) (Units.To(5 * ops / sec, opspersec))
    // The giga and tera variants derive from opspersec.
    check "gigaopspersec unit" opspersec.Unit gigaopspersec.Unit
    check "gigaopspersec quantity" giga gigaopspersec.Quantity
    check "teraopspersec quantity" tera teraopspersec.Quantity
    check "opspersec label" "op/sec" opspersec.AltUnit
    check "gigaopspersec label" "gigaop/sec" gigaopspersec.AltUnit
    check "teraopspersec label" "teraop/sec" teraopspersec.AltUnit
    check "To teraop/sec in gigaop/sec" (Some("1,000 gigaop/sec", 7)) (Units.To(teraopspersec, gigaopspersec))
    check "opspersec squared latex" "\\left(\\frac{{op}}{{sec}}\\right)^{2}" (latex (basisOf "opspersec^2" (opspersec ** 2)).Notation)
    // Automatic display describes every compute speed in flop terms.
    check "describe an ops rate" "5 teraflop/sec (flop/s)" (simplifyUnitDesc (5 * teraopspersec))
    check "describe a flop rate" "5 teraflop/sec (flop/s)" (simplifyUnitDesc (5 * teraflops))
    check "flop/sec description" "flop/s" (trylookupUnit flops.Unit)
    check "op/sec description" "flop/s" (trylookupUnit opspersec.Unit)

    printfn "unit display smoke: all checks passed"
finally
    setInfix ()
