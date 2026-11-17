// Precision checks for simplifyUnitDescAux; build bin/factor-check first.
#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.75"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "nuget: FSharp.Data, 6.4.0"
#r "../bin/factor-check/Simple-Symbolics.dll"
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.Units
open MathNet.Symbolics.Utils
let check name expected actual = if expected <> actual then failwithf "%s: expected %A got %A" name expected actual
setInfix()
let exact = simplifyUnitDescAux true id
check "exact named" "(100/3) cm" (exact ((1Q/3Q)*meter))
check "dimensionless" "1/3" (exact (Units(1Q/3Q,1Q)))
check "unknown dimension" "(1/3) widget" (exact (Units(1Q/3Q,symbol "widget")))
check "unsupported power" "1/3 sqrt(meters)" (exact (Units(1Q/3Q,meter.Unit ** (1Q/2Q))))
let checkPolicy name value =
    let mutable calls = 0
    let output = simplifyUnitDescAux true (fun _ -> calls <- calls + 1; symbol "shown") value
    check (name + " calls") 1 calls
    if not (output.Contains "shown") then failwithf "%s: %s" name output
checkPolicy "named" ((1Q/3Q)*meter)
checkPolicy "compound" (W/sec)
checkPolicy "unknown" (Units(1Q/3Q,symbol "widget"))
checkPolicy "dimensionless" (Units(1Q/3Q,1Q))
checkPolicy "fractional power" (Units(1Q/3Q,meter.Unit ** (1Q/2Q)))
let interval = Interval(1Q/3Q,2Q/3Q)
check "interval" (fmt interval + " widget") (exact (Units(interval,symbol "widget")))
setLatex()
checkPolicy "latex named" ((1Q/3Q)*meter)
checkPolicy "latex compound" (W/sec)
setInfix()
printfn "precision checks passed"
