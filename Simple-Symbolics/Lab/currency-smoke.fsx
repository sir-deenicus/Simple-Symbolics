// Temp smoke test for CurrencyUtils.fs — references built DLL + matching nuget deps.
// Run: dotnet fsi Lab/currency-smoke.fsx   (from the Simple-Symbolics project dir)

#r "nuget: FSharp.Data, 6.4.0"
#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.72"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "../bin/Debug/net8/Simple-Symbolics.dll"

open System
open MathNet.Symbolics.Currencies

let mutable failures = 0
let check name cond =
    if cond then printfn "  PASS  %s" name
    else failures <- failures + 1; printfn "  FAIL  %s" name

printfn "== CurrencyUtils smoke test =="

// 1. JsonProvider type erases & parses the embedded template correctly.
let sample = CurrencyProvider.Parse CurrencyTemplate
check "template parses" (sample.Rates.Length = 2)
check "base currency = USD" (sample.BaseCurrency = "USD")
let ngn = sample.Rates |> Array.find (fun r -> r.CurrencyCode = "NGN")
check "NGN rate field reads" (ngn.Rate = 362.63M)
check "currency name reads" (ngn.CurrencyName = "Naira")

// 2. checkCurrency against the default (empty) map returns nan.
check "checkCurrency miss -> nan" (Double.IsNaN(checkCurrency 0.0 "ZZZ"))

// 3. buildCurrencyMap — network dependent; report but don't fail the suite.
let tmp = IO.Path.Combine(IO.Path.GetTempPath(), "currency-smoke-" + string (Guid.NewGuid()))
IO.Directory.CreateDirectory tmp |> ignore
try
    let m = buildCurrencyMap tmp
    printfn "  INFO  buildCurrencyMap returned %d rates (network OK)" m.Count
with ex ->
    printfn "  INFO  buildCurrencyMap skipped (offline?): %s" ex.Message

printfn "== done: %d failure(s) ==" failures
if failures > 0 then exit 1
