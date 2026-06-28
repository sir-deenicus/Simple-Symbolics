/// <summary>
/// Trigonometric function simplification, evaluation from lookup tables, and identity-based rewriting.
/// </summary>
module MathNet.Symbolics.Trigonometry

open Prelude.Common
open Utils
open MathNet.Symbolics.Operators
open MathNet.Numerics
open MathNet.Symbolics
open NumberProperties
open Equations

/// <summary>Symbolic constant pi.</summary>
let Pi = Constants.pi

/// <summary>Determines whether a Function value is a trigonometric function (sin, cos, tan, sec, cot, or their inverses).</summary>
let isTrigonometricFunction =
    function
    | Function.Cos
    | Function.Sin
    | Function.Tan
    | Function.Sec
    | Function.Cot
    | Function.Acos
    | Function.Asin
    | Function.Atan
    | Function.Asec
    | Function.Acot -> true
    | _ -> false

/// <summary>Active pattern matching a sin function, returning the argument.</summary>
let (|IsSin|_|) =
    function
    | Function(Sin, e) -> Some e
    | _ -> None

/// <summary>Active pattern matching a cos function, returning the argument.</summary>
let (|IsCos|_|) =
    function
    | Function(Cos, e) -> Some e
    | _ -> None

/// <summary>Active pattern matching a tan function, returning the argument.</summary>
let (|IsTan|_|) =
    function
    | Function(Tan, e) -> Some e
    | _ -> None

/// <summary>Active pattern matching a cot function, returning the argument.</summary>
let (|IsCot|_|) =
    function
    | Function(Cot, e) -> Some e
    | _ -> None

/// <summary>Active pattern matching a sec function, returning the argument.</summary>
let (|IsSec|_|) =
    function
    | Function(Sec, e) -> Some e
    | _ -> None

/// <summary>Active pattern matching a csc function, returning the argument.</summary>
let (|IsCsc|_|) =
    function
    | Function(Csc, e) -> Some e
    | _ -> None

/// <summary>
/// Lookup tables for exact trigonometric values at common angles (0, π/6, π/4, π/3, π/2, π, 3π/2, 2π) and their transformations.
/// Covers all four quadrants via angle shifting to provide comprehensive lookups for sin, cos, tan, and arctan.
/// </summary>
module TrigTables =

    /// <summary>Drops the first element and takes the next 3 (used to generate quadrant-shifted angles).</summary>
    let internal take3 xs = xs |> List.tail |> List.take 3

    /// <summary>The 8 canonical angles in [0, 2π): 0, π/6, π/4, π/3, π/2, π, 3π/2, 2π.</summary>
    let angles =
        [ 0Q
          Constants.pi / 6Q
          Constants.pi / 4Q
          Constants.pi / 3Q
          Constants.pi / 2Q
          Constants.pi
          3 * Constants.pi / 2Q
          2 * Constants.pi ]

    /// <summary>Exact cosine values for the 8 canonical angles.</summary>
    let cosineVals = [ 1Q; sqrt (3Q) / 2; sqrt (2Q) / 2; 1 / 2Q; 0Q; -1Q; 0Q; 1Q ]

    /// <summary>Exact sine values for the 8 canonical angles.</summary>
    let sineVals = [ 0Q; 1 / 2Q; sqrt (2Q) / 2; sqrt (3Q) / 2; 1Q; 0Q; -1Q; 0Q ]

    /// <summary>Exact tangent values for the 8 canonical angles (undefined where tan is undefined).</summary>
    let tanVals = [ 0Q; sqrt (3Q) / 3; 1Q; sqrt 3Q; undefined; 0Q; undefined; 0Q ]

    /// <summary>Angles in quadrant II derived by reflecting the first 3 canonical angles across π/2.</summary>
    let angles2 = angles |> take3 |> List.map (fun a -> Pi / 2 + (Pi / 2Q - a))

    /// <summary>Angles in quadrant III derived by shifting the first 3 canonical angles by π.</summary>
    let angles3 = angles |> take3 |> List.map ((+) Pi)

    /// <summary>Angles in quadrant IV derived by reflecting the quadrant III angles across 3π/2.</summary>
    let angles4 = angles3 |> List.map (fun a -> 3 * Pi / 2 + (3 * Pi / 2Q - a))

    /// <summary>Cosine pairs for quadrant II (cosine is negative in QII).</summary>
    let costable2 = List.zip angles2 (List.map ((*) -1) (take3 cosineVals))

    /// <summary>Cosine pairs for quadrant III (cosine is negative in QIII).</summary>
    let costable3 = List.zip angles3 (List.map ((*) -1) (take3 cosineVals))

    /// <summary>Cosine pairs for quadrant IV (cosine is positive in QIV).</summary>
    let costable4 = List.zip angles4 (take3 cosineVals)

    /// <summary>Sine pairs for quadrant II (sine is positive in QII).</summary>
    let sintable2 = List.zip angles2 (take3 sineVals)

    /// <summary>Sine pairs for quadrant III (sine is negative in QIII).</summary>
    let sintable3 = List.zip angles3 (List.map ((*) -1) (take3 sineVals))

    /// <summary>Sine pairs for quadrant IV (sine is negative in QIV).</summary>
    let sintable4 = List.zip angles4 (List.map ((*) -1) (take3 sineVals))

    /// <summary>Complete cosine lookup dictionary covering all four quadrants.</summary>
    let cosineLookUp =
        Dict.ofSeq (List.zip angles cosineVals @ costable2 @ costable3 @ costable4)

    /// <summary>Complete sine lookup dictionary covering all four quadrants.</summary>
    let sineLookUp =
        Dict.ofSeq (List.zip angles sineVals @ sintable2 @ sintable3 @ sintable4)

    /// <summary>Tangent lookup dictionary for the 8 canonical angles.</summary>
    let tanLookUp = Dict.ofSeq (List.zip angles tanVals)

    /// <summary>Arctan lookup dictionary mapping common rational values to their principal angles in [-π/3, π/3].</summary>
    let aTanLookUp =
        Dict.ofSeq
            [ -sqrt(3Q), -Pi / 3
              -1Q, -Pi / 4
              -1 / sqrt (3Q), -Pi / 6
              0Q, 0Q
              1 / sqrt (3Q), Pi / 6
              1Q, Pi / 4
              sqrt 3Q, Pi / 3 ]


/// <summary>Evaluates atan2(y, x) for rational arguments, returning a symbolic expression.</summary>
let rec evalAtan y x =
    let xn, yn = ofRational x, ofRational y

    if x > 0N then
        arctan (yn / xn)
    elif x < 0N && y >= 0N then
        Trigonometric.simplify (simplifyWithTable (arctan (yn / xn)) + Pi)
    elif x < 0N && y < 0N then
        Trigonometric.simplify (simplifyWithTable (arctan (yn / xn)) - Pi)
    elif x = 0N && y > 0N then
        Pi / 2
    elif x = 0N && y < 0N then
        -Pi / 2
    else
        Undefined

/// <summary>Simplifies trigonometric functions by looking up exact values from precomputed tables.</summary>
and simplifyWithTable =
    function
    | Function(Cos, n) as cosx -> TrigTables.cosineLookUp.TryFind n |> Option.defaultValue cosx
    | Function(Sin, n) as sinx -> TrigTables.sineLookUp.TryFind n |> Option.defaultValue sinx
    | Function(Tan, n) as tanx -> TrigTables.tanLookUp.TryFind n |> Option.defaultValue tanx
    | Function(Atan, x) as atanx -> TrigTables.aTanLookUp.TryFind x |> Option.defaultValue atanx
    | FunctionN(Atan, [ a; b ]) as atanx ->
        match a, b with
        | Number x, Number y ->
            let atanx' = evalAtan x y
            atanx' |> TrigTables.aTanLookUp.TryFind |> Option.defaultValue atanx'
        | _ -> atanx
    | x -> x

/// <summary>Trigonometric simplification: applies the standard MathNet trigonometric simplifier followed by table-based exact value lookup.</summary>
let simplify x =
    simplifyWithTable (Trigonometric.simplify x)

/// <summary>Symbol x for use in trig identity definitions.</summary>
let x = symbol "x"
/// <summary>Symbol y for use in trig identity definitions.</summary>
let y = symbol "y"
/// <summary>Symbol a for use in trig identity definitions.</summary>
let a = symbol "a"
/// <summary>Symbol b for use in trig identity definitions.</summary>
let b = symbol "b"

/// Standard list of trigonometric identity pairs (left <=> right) for rewriting.
let TrigEqualities =
    [ tan x <=> sin x / cos x
      cot x <=> 1 / tan x
      sec x <=> 1 / cos x
      csc x <=> 1 / sin x
      (sin x) ** 2 + (cos x) ** 2 <=> 1Q
      (tan x) ** 2 + 1 <=> (sec x) ** 2
      cos x <=> sin (Pi / 2 - x)
      sin x <=> cos (Pi / 2 - x)
      sin (2 * x) <=> 2 * sin x * cos x      
      cos (2 * x) <=> (cos x) ** 2 - (sin x) ** 2
      tan (2 * x) <=> (2 * tan x) / (1 - (tan x) ** 2)
      2 * sin x * cos x <=> (2 * tan x) / (1 + (tan x) ** 2)
      sin x * cos y <=> (sin (x + y) + sin (x - y)) / 2
      cos x * sin y <=> (sin (x + y) - sin (x - y)) / 2
      cos x * cos y <=> (cos (x + y) + cos (x - y)) / 2
      sin x * sin y <=> (cos (x - y) - cos (x + y)) / 2
      sin (a + b) <=> sin a * cos b + cos a * sin b
      sin (a - b) <=> sin a * cos b - cos a * sin b
      cos (a + b) <=> cos a * cos b - sin a * sin b
      cos (a - b) <=> cos a * cos b + sin a * sin b 
      tan (a + b) <=> (tan a + tan b) / (1 - tan a * tan b)
      tan (a - b) <=> (tan a - tan b) / (1 + tan a * tan b)]

/// <summary>Applies trigonometric identity rewrites to an expression (tan↔sin/cos, double-angle, sum/product rules, etc.).</summary>
let applyTrigEquality =
    function
    | Function(Tan, x) -> sin x / cos x
    | Divide(Function(Sin, x), Function(Cos, _)) -> tan x
    | Function(Cot, x) -> 1 / tan x
    | Divide(Number n, Function(Tan, x)) when n = 1N -> cot x
    | Function(Sec, x) -> 1 / cos x
    | Divide(Number n, Function(Cos, x)) when n = 1N -> sec x
    | Function(Csc, x) -> 1 / sin x
    | Divide(Number n, Function(Sin, x)) when n = 1N -> csc x
    | Sum [ Power(Function(Sin, _), Number n); Power(Function(Cos, _), Number m) ] when n = 2N && m = 2N -> 1Q
    | Sum [ Power(Function(Cos, _), Number n); Power(Function(Sin, _), Number m) ] when n = 2N && m = 2N -> 1Q
    | Power(Function(Tan, x), Number n) when n = 2N -> (sec x) ** 2 - 1
    | Power(Function(Sec, x), Number n) when n = 2N -> (tan x) ** 2 + 1
    | Function(Cos, x) -> sin (Pi / 2 - x)
    | Function(Sin, x) -> cos (Pi / 2 - x)
    | Function(Sin, Product [ Number n; x ]) when n = 2N -> 2 * sin x * cos x
    | Function(Cos, Product [ Number n; x ]) when n = 2N -> (cos x) ** 2 - (sin x) ** 2
    | Function(Tan, Product [ Number n; x ]) when n = 2N -> (2 * tan x) / (1 - (tan x) ** 2)
    | Product [ Number n; Function(Sin, x); Function(Cos, y) ] when n = 2N && x = y -> (2 * tan x) / (1 + (tan x) ** 2)
    | Product [Function (Sin, x); Function (Cos, y)] -> (sin (x + y) + sin (x - y)) / 2
    | Product [Function (Cos, x); Function (Sin, y)] -> (sin (x + y) - sin (x - y)) / 2
    | Product [Function (Cos, x); Function (Cos, y)] -> (cos (x + y) + cos (x - y)) / 2
    | Product [Function (Sin, x); Function (Sin, y)] -> (cos (x - y) - cos (x + y)) / 2
    | Function(Sin, Sum [ a; b ]) -> sin a * cos b + cos a * sin b
    | Function(Sin, Minus(a, b)) -> sin a * cos b - cos a * sin b
    | Function(Cos, Sum [ a; b ]) -> cos a * cos b - sin a * sin b
    | Function(Cos, Minus(a, b)) -> cos a * cos b + sin a * sin b
    | Function(Tan, Sum [ a; b ]) -> (tan a + tan b) / (1 - tan a * tan b)
    | Function(Tan, Minus(a, b)) -> (tan a - tan b) / (1 + tan a * tan b)
    | x -> x

        
/// <summary>
/// Individual trigonometric identity rewriting functions, each handling a specific transformation (tan↔sin/cos, double-angle, sum/product rules, etc.).
/// </summary>
module TrigEqualities = 
    /// <summary>Rewrites tan(x) as sin(x)/cos(x).</summary>
    let tanToSinCos = function 
        | Function(Tan, x) -> sin x / cos x
        | x -> x
    
    /// <summary>Rewrites sin(x)/cos(x) as tan(x).</summary>
    let sinCosToTan = function
        | Divide(Function(Sin, x), Function(Cos, _)) -> tan x
        | x -> x

    /// <summary>Rewrites cot(x) as 1/tan(x).</summary>
    let cotToTan = function
        | Function(Cot, x) -> 1 / tan x
        | x -> x

    /// <summary>Rewrites 1/tan(x) as cot(x).</summary>
    let tanToCot = function
        | Divide(Number n, Function(Tan, x)) when n = 1N -> cot x
        | x -> x

    /// <summary>Rewrites sec(x) as 1/cos(x).</summary>
    let secToCos = function
        | Function(Sec, x) -> 1 / cos x
        | x -> x

    /// <summary>Rewrites 1/cos(x) as sec(x).</summary>
    let cosToSec = function
        | Divide(Number n, Function(Cos, x)) when n = 1N -> sec x
        | x -> x

    /// <summary>Rewrites csc(x) as 1/sin(x).</summary>
    let cscToSin = function
        | Function(Csc, x) -> 1 / sin x
        | x -> x

    /// <summary>Rewrites 1/sin(x) as csc(x).</summary>
    let sinToCsc = function
        | Divide(Number n, Function(Sin, x)) when n = 1N -> csc x
        | x -> x

    /// <summary>Rewrites sin²(x)+cos²(x) to 1.</summary>
    let pythagoreanIdentity = function
        | Sum [ Power(Function(Sin, x), Number n); Power(Function(Cos, y), Number m) ] when n = 2N && m = 2N -> 1Q
        | Sum [ Power(Function(Cos, x), Number n); Power(Function(Sin, y), Number m) ] when n = 2N && m = 2N -> 1Q
        | x -> x

    /// <summary>Rewrites tan²(x) as sec²(x)-1.</summary>
    let pythagoreanIdentityTan = function
        | Power(Function(Tan, x), Number n) when n = 2N -> (sec x) ** 2 - 1
        | x -> x

    /// <summary>Rewrites sec²(x) as tan²(x)+1.</summary>
    let pythagoreanIdentitySec = function
        | Power(Function(Sec, x), Number n) when n = 2N -> (tan x) ** 2 + 1
        | x -> x

    /// <summary>Rewrites cos(x) as sin(π/2 - x).</summary>
    let cosToSin = function
        | Function(Cos, x) -> sin (Pi / 2 - x)
        | x -> x

    /// <summary>Rewrites sin(x) as cos(π/2 - x).</summary>
    let sinToCos = function
        | Function(Sin, x) -> cos (Pi / 2 - x)
        | x -> x

    /// <summary>Rewrites sin(2x) as 2 sin(x) cos(x).</summary>
    let doubleAngleSin = function
        | Function(Sin, Product [ Number n; x ]) when n = 2N -> 2 * sin x * cos x
        | x -> x

    /// <summary>Rewrites cos(2x) as cos²(x)-sin²(x).</summary>
    let doubleAngleCos = function
        | Function(Cos, Product [ Number n; x ]) when n = 2N -> (cos x) ** 2 - (sin x) ** 2
        | x -> x

    /// <summary>Rewrites 2 sin(x) cos(x) as 2 tan(x)/(1+tan²(x)).</summary>
    let doubleAngleSinTan = function
        | Product [ Number n; Function(Sin, x); Function(Cos, y) ] when n = 2N && x = y -> (2 * tan x) / (1 + (tan x) ** 2)
        | x -> x

    /// <summary>Rewrites sin(x)cos(y) as (sin(x+y)+sin(x-y))/2.</summary>
    let productRuleSinCos = function
        | Product [Function (Sin, x); Function (Cos, y)] -> (sin (x + y) + sin (x - y)) / 2
        | x -> x

    /// <summary>Rewrites cos(x)sin(y) as (sin(x+y)-sin(x-y))/2.</summary>
    let productRuleCosSin = function
        | Product [Function (Cos, x); Function (Sin, y)] -> (sin (x + y) - sin (x - y)) / 2
        | x -> x

    /// <summary>Rewrites cos(x)cos(y) as (cos(x+y)+cos(x-y))/2.</summary>
    let productRuleCosCos = function
        | Product [Function (Cos, x); Function (Cos, y)] -> (cos (x + y) + cos (x - y)) / 2
        | x -> x

    /// <summary>Rewrites sin(x)sin(y) as (cos(x-y)-cos(x+y))/2.</summary>
    let productRuleSinSin = function
        | Product [Function (Sin, x); Function (Sin, y)] -> (cos (x - y) - cos (x + y)) / 2
        | x -> x

    /// <summary>Rewrites sin(a+b) as sin(a)cos(b)+cos(a)sin(b).</summary>
    let sinAddition = function
        | Function(Sin, Sum [ a; b ]) -> sin a * cos b + cos a * sin b
        | x -> x

    /// <summary>Rewrites sin(a-b) as sin(a)cos(b)-cos(a)sin(b).</summary>
    let sinSubtraction = function
        | Function(Sin, Minus(a, b)) -> sin a * cos b - cos a * sin b
        | x -> x

    /// <summary>Rewrites cos(a+b) as cos(a)cos(b)-sin(a)sin(b).</summary>
    let cosAddition = function
        | Function(Cos, Sum [ a; b ]) -> cos a * cos b - sin a * sin b
        | x -> x

    /// <summary>Rewrites cos(a-b) as cos(a)cos(b)+sin(a)sin(b).</summary>
    let cosSubtraction = function   
        | Function(Cos, Minus(a, b)) -> cos a * cos b + sin a * sin b
        | x -> x

    /// <summary>Rewrites tan(a+b) as (tan(a)+tan(b))/(1-tan(a)tan(b)).</summary>
    let tanAddition = function
        | Function(Tan, Sum [ a; b ]) -> (tan a + tan b) / (1 - tan a * tan b)
        | x -> x

    /// <summary>Rewrites tan(a-b) as (tan(a)-tan(b))/(1+tan(a)tan(b)).</summary>
    let tanSubtraction = function
        | Function(Tan, Minus(a, b)) -> (tan a - tan b) / (1 + tan a * tan b)
        | x -> x
         




