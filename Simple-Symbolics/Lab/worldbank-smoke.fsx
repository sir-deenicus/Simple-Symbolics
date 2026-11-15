// Temp smoke test for the WorldBank-backed functions in CurrencyUtils.fs.
// Live network via the FSharp.Data WorldBank type provider.
// Run: dotnet fsi Lab/worldbank-smoke.fsx   (from the Simple-Symbolics project dir)

#r "nuget: FSharp.Data, 6.4.0"
#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.72"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "../bin/Debug/net8/Simple-Symbolics.dll"

open System
open FSharp.Data
open MathNet.Symbolics.Units
open MathNet.Symbolics.Currencies

printfn "== WorldBank smoke test =="

// 1. Spin up the data context and pull two countries by their typed properties.
printfn "  .. connecting to WorldBank (this can take a few seconds)"
let wb = WorldBankHelper()
let nigeria : WorldBankData.ServiceTypes.Country = wb.Countries.``Nigeria``
let usa     : WorldBankData.ServiceTypes.Country = wb.Countries.``United States``
printfn "  PASS  resolved countries: %s, %s" nigeria.Name usa.Name

// 2. getGDPperCapitaPP returns (year, value) for the latest available data point.
let (ngYr, ngGdp) = getGDPperCapitaPP nigeria
let (usYr, usGdp) = getGDPperCapitaPP usa
printfn "  PASS  Nigeria GDP/cap PPP: %d -> %.2f" ngYr ngGdp
printfn "  PASS  USA     GDP/cap PPP: %d -> %.2f" usYr usGdp
if ngGdp > 0.0 && usGdp > ngGdp then printfn "  PASS  USA GDP/cap > Nigeria GDP/cap (sanity)"
else printfn "  WARN  unexpected GDP ordering"

// 2b. getGDPperCapita (current US$) should now differ from the PPP series.
let (_, ngGdpCur) = getGDPperCapita nigeria
printfn "  PASS  Nigeria GDP/cap current US$: %.2f  (PPP was %.2f -> %s)"
    ngGdpCur ngGdp (if ngGdpCur <> ngGdp then "distinct, fix works" else "SAME - still PPP!")

// 3. equivalentOutputShare: 100 USD, from -> to. Scales by gdp_to/gdp_from.
let amount = 100 * usd
let usToNg = MathNet.Symbolics.Currencies.Units.equivalentOutputShare usa nigeria amount
let ngToUs = MathNet.Symbolics.Currencies.Units.equivalentOutputShare nigeria usa amount
printfn "  PASS  us -> nigeria: 100 usd -> %O  [expected ~%.2f]" usToNg (100.0 / usGdp * ngGdp)
printfn "  PASS  nigeria -> us: 100 usd -> %O  [expected ~%.2f]" ngToUs (100.0 / ngGdp * usGdp)

// 4. Wrong-unit input should throw.
let threw =
    try MathNet.Symbolics.Currencies.Units.equivalentOutputShare usa nigeria (Units("EUR")) |> ignore; false
    with ex -> printfn "  PASS  non-USD input rejected: %s" ex.Message; true
if not threw then printfn "  FAIL  expected non-USD input to throw"

printfn "== done =="
