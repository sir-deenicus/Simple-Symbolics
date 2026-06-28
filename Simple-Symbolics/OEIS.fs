    
/// <summary>Client for the OEIS (On-Line Encyclopedia of Integer Sequences) API.
/// Provides overloaded `query` methods accepting strings, integer sequences, rational sequences, or symbolic expressions.</summary>
module MathNet.Symbolics.OEIS

open System
open System.Net.Http
open MathNet.Numerics
open NumberProperties 
open FSharp.Data

/// <summary>Path to the sample JSON file used by the JSON type provider.</summary>
let [<Literal>] oeisjsonpath = __SOURCE_DIRECTORY__  +  "/oeis-search.json"

/// <summary>JSON type provider inferred from the sample OEIS response.</summary>
type OEIntegerSequences = JsonProvider<oeisjsonpath>

/// <summary>Provides static methods for querying the OEIS database.</summary>
type OEIS() =
    /// <summary>Searches the OEIS by a raw query string and returns the results, if any.</summary>
    static member query (str: string) =
        let url = sprintf "https://oeis.org/search?fmt=json&q=%s" str
        use client = new HttpClient()

        let res = client.GetStringAsync(url).Result |> OEIntegerSequences.Parse

        if res.Count = 0 then None else res.Results |> Some

    /// <summary>Searches the OEIS by an integer sequence. The numbers are comma-separated and submitted as a query.</summary>
    static member query (nums: int seq) =
        let str =
            nums
            |> Seq.map string
            |> String.concat ","
        OEIS.query str

    /// <summary>Searches the OEIS by a sequence of rational numbers. Queries numerators and denominators separately, returning both result sets.</summary>
    static member query (nums: BigRational seq) =
        let strnums =
            nums
            |> Seq.map (fun r -> string r.Numerator)
            |> String.concat ","
        let strdens =
            nums
            |> Seq.map (fun r -> string r.Denominator)
            |> String.concat ","

        let r1 = OEIS.query strnums
        let r2 = OEIS.query strdens
        r1, r2

    /// <summary>Searches the OEIS by a sequence of symbolic expressions. Drops non-rational expressions, then delegates to the BigRational overload.</summary>
    static member query (nums: Expression seq) =
        [ for n in nums do
            match Expression.toRational n with
            | Some n -> yield n
            | _ -> () ]
        |> OEIS.query