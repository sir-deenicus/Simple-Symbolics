/// <summary>Utilities for number formatting, type conversions, and numerical properties of symbolic expressions.</summary>
module MathNet.Symbolics.NumberProperties

open Prelude.Math
open MathNet.Symbolics.Utils
open FSharp.Core.Operators
open Prelude.Common
open MathNet.Numerics
open MathNet
open System
open PeterO.Numbers

/// <summary>Converts a power-of-10 exponent to an English magnitude suffix (e.g., 6 -> " million").</summary>
let pow10ToString = function 
    | x when x < 3 -> ""
    | 6 -> " million"
    | 9 -> " billion"
    | 12 -> " trillion"
    | 15 -> " quadrillion"
    | 18 -> " quintillion"
    | 21 -> " sextillion"
    | 24 -> " septillion"
    | 27 -> " octillion"
    | 30 -> " nonillion"
    | 33 -> " decillion"
    | 36 -> " undecillion"
    | 39 -> " duodecillion"
    | 42 -> " tredecillion"
    | 45 -> " quattuordecillion" 
    | x -> $"10^{x}" 

/// <summary>Converts a power-of-10 exponent to an SI prefix string (e.g., 6 -> " mega").</summary>
let pow10ToSIPrefix = function 
    | x when x < 3 -> ""
    | 6 -> " mega"
    | 9 -> " giga"
    | 12 -> " tera"
    | 15 -> " peta"
    | 18 -> " exa"
    | 21 -> " zetta"
    | 24 -> " yotta" 
    | x -> $"×10^{x} " 

/// <summary>Formats a float as an English-readable number with large-number magnitude suffixes.</summary>
let numberToEnglish n (x:float) =
    let culture = System.Globalization.CultureInfo.InvariantCulture
    if x = 0. then "zero"
    elif absf x < 1_000_000. then
        let magnitude = log10bucket n (absf x)
        let bucketed = if x < 0. && magnitude <> 0. then -magnitude else magnitude
        if n > 6 then bucketed.ToString(culture)
        else bucketed.ToString("N" + string n, culture)
    else
        let p = floorf(log10f (absf x))
        let r = bucketRange 0 3. p
        sprintf "%g%s" (round n (x / 10. ** r)) (pow10ToString (int r))

type Numerics.BigInteger with
    /// <summary>Extension to parse a BigInteger from a decimal string.</summary>

    static member FromString(str : string) =
        let nsign =
            if str.Length > 0 && str.[0] = '-' then -1I
            else 1I

        let charnums =
            let dl = Seq.toList str
            if nsign = -1I then dl.[1..]
            else dl

        let p = charnums.Length - 1

        let i, _ =
            charnums
            |> Seq.fold (fun (n, p) d ->
                n + bigint (int (string d)) * 10I ** p, p - 1) (0I, p)

        nsign * i

/// <summary>Extension to convert between ERational and BigRational types.</summary>
type ERational with
    /// <summary>Converts an ERational to a BigRational.</summary>
    static member FromBigRational(q:BigRational) =
        let n = EInteger.FromString(string q.Numerator)
        let d = EInteger.FromString (string q.Denominator)

        ERational.Create(n,d)

    /// <summary>Converts a BigRational to an ERational.</summary>
    static member ToBigRational(q:ERational) =
        let n = BigInteger.FromString(string q.Numerator)
        let d = BigInteger.FromString (string q.Denominator)
        BigRational.FromBigIntFraction(n,d)


/// <summary>Operations on BigRational values: rounding, conversion, decimal expansion.</summary>
module BigRational =
    /// <summary>Checks whether a BigRational is approximately an integer value.</summary>
    let approximatelyInt x =
        if abs(floor x - x) < 0.000001 then true
        else
            let ratio = (floor x) / x
            ratio > 0.999999 && ratio < 1.000001

    /// <summary>Converts a repeating decimal to a BigRational. Limited by decimal range.</summary>
    let fromRepeatingDecimal (df : Decimal) =
        let len = float ((string (df - floor df)).Length - 2)
        let pow10 = decimal (10. ** len)
        if abs df < 1M then
            BigRational.FromIntFraction
                (int (df * pow10), int (floor (pow10 - df)))
        else
            BigRational.FromIntFraction
                (int (df * pow10 - floor df), int (pow10 - 1M))

    /// <summary>Integer floor of a BigRational: the largest integer not above it, so -5/2 gives -3.</summary>
    let floor (q : BigRational) =
        let quotient = BigInteger.Divide(q.Numerator, q.Denominator)
        let inexact = not (BigInteger.Remainder(q.Numerator, q.Denominator)).IsZero
        if q.Numerator.Sign < 0 && inexact then quotient - 1I else quotient

    /// <summary>Integer ceiling of a BigRational: the smallest integer not below it, so -5/2 gives -2.</summary>
    let ceil (q : BigRational) = -(floor (-q))

    let private requirePositive name (q : BigRational) =
        if q.Numerator.Sign <= 0 then
            invalidArg "q" (sprintf "BigRational.%s needs a positive number, got %s" name (q.ToString()))

    /// <summary>Base-10 logarithm of a BigRational, returned as a BigRational.</summary>
    let log10 (q : BigRational) =
        requirePositive "log10" q
        BigInteger.Log10(q.Numerator) - BigInteger.Log10(q.Denominator)
        |> decimal |> BigRational.FromDecimal

    /// <summary>Natural logarithm of a BigRational, returned as a BigRational.</summary>
    let log (q : BigRational) =
        requirePositive "log" q
        BigInteger.Log(q.Numerator) - BigInteger.Log(q.Denominator)
        |> decimal |> BigRational.FromDecimal

    /// <summary>Converts a float64 to a BigRational via ERational.</summary>
    let fromFloat64 (f : float) =
        f |> ERational.FromDouble |> ERational.ToBigRational

    /// <summary>Produces the decimal expansion of a BigRational as a lazy sequence of digits. Terminates when the remainder reaches zero, otherwise continues indefinitely. First element is the sign (-1 or 1).</summary>
    let decimalExpansion (q : BigRational) =
        let n, r, leadingZeros, numsign =
            let qnum, qden, nsign = BigInteger.Abs q.Numerator, BigInteger.Abs q.Denominator, q.Sign
            if qnum < qden && q <> 0N then
                let p10 =
                    ceilf (BigInteger.Log10(qden) - BigInteger.Log10(qnum))
                    |> int
                let num = qnum * 10I ** p10
                num / qden, BigInteger.Remainder(num, qden), p10, nsign
            else
                qnum / qden, BigInteger.Remainder(qnum, qden), 0, nsign

        let rec remloop p =
            seq {
                let d = p / q.Denominator
                let m = d * q.Denominator
                yield (int d)
                if p - m = 0I then ()
                else yield! (remloop ((p - m) * 10I))
            }

        seq {
            yield numsign
            yield! (List.replicate leadingZeros 0)
            yield (int n)
            yield! (remloop (r * 10I))
        }

    /// <summary>Extracts the first `take` decimal digits of a BigRational (long division). Requires numerator >= denominator. Returns (integerPart, (digitList, terminated)) where terminated=true means the decimal ended naturally, false means it was truncated at `take` digits.</summary>
    let decimalPart take (q:BigRational) =
        if q.Numerator < q.Denominator then
            failwith "magnitude must be > 1"
        else
            let n = q.Numerator/ q.Denominator
            let r = BigInteger.Remainder(q.Numerator, q.Denominator)
            let rec remloop l steps p =
                if steps >= take then List.rev l, false
                else
                    let d = p / q.Denominator
                    let m = d * q.Denominator
                    if p-m = 0I then List.rev (d::l), true
                    else remloop (d::l) (steps + 1) ((p-m)*10I)
            n, remloop [] 0 (r*10I)


/// <summary>Extension members on Expression for numeric conversions and formatting.</summary>
type Expression with
    /// <summary>Returns the formatted string representation of this expression.</summary>
    member t.ToFormattedString() = expressionFormater t
    /// <summary>Attempts to evaluate this expression to a float value.</summary>
    member t.ToFloat() = try Some (Evaluate.evaluate (Map.empty) t).RealValue with _ -> None
    /// <summary>Evaluates this expression to a complex value.</summary>
    member t.ToComplex() = (Evaluate.evaluate (Map.empty) t).ComplexValue
    /// <summary>Attempts to extract the integer floor of this expression if it is a Number.</summary>
    member t.ToBigInt() =
        match t with
        | Number n -> Some (BigRational.floor n)
        | _ -> None 
    /// <summary>Converts this expression to an int (fails if not a number).</summary>
    member t.ToInt() =
        match t with
        | Number n -> int n
        | _ -> failwith "not a number"
    /// <summary>Attempts to extract the rational value of this expression.</summary>
    member t.ToRational() =
        match t with
        | Number n -> Some n
        | _ -> None

/// <summary>Matches real-valued constants (excludes the imaginary unit I).</summary>
let (|RealConstant|_|) =
    function
    | Constant Constant.I -> None
    | Constant c -> Some c
    | _ -> None

/// <summary>Matches real-valued approximations.</summary>
let (|RealApproximation|_|) =
    function
    | Approximation (Approximation.Real r) -> Some r
    | _ -> None
      
/// <summary>Conversion and classification functions for symbolic expressions.</summary>
module Expression =
    open MathNet.Symbolics
    open System

    /// <summary>Creates an expression from a decimal value.</summary>
    let fromDecimal f = BigRational.FromDecimal f |> Expression.FromRational
    /// <summary>Creates an expression from a float64 value.</summary>
    let fromFloat64 f = BigRational.fromFloat64 f |> Expression.FromRational
    /// <summary>Creates an expression from a repeating decimal.</summary>
    let fromDecimalRepeating n =
        BigRational.fromRepeatingDecimal n |> Expression.FromRational
    /// <summary>Attempts to evaluate an expression to a float.</summary>
    let toFloat (x : Expression) = x.ToFloat()
    /// <summary>Evaluates an expression to a float or throws.</summary>
    let forceToFloat (x:Expression) = x.ToFloat() |> Option.get
    /// <summary>Converts an expression to an integer.</summary>
    let toInt (i : Expression) = i.ToInt()
    /// <summary>Extracts the big integer value of an expression.</summary>
    let toBigInt(i:Expression) = i.ToBigInt()
    /// <summary>Extracts the rational value of an expression.</summary>
    let toRational (i : Expression) = i.ToRational()
    /// <summary>Formats an expression as a plain infix string.</summary>
    let toPlainString = Infix.format
    /// <summary>Formats an expression using its structured formatter.</summary>
    let toFormattedString (e : Expression) = e.ToFormattedString()
    let private toSigDigitStringFor (formatExpr : Expression -> string) (times : string) digits (x : float) =
        if x = 0. || Double.IsNaN x || Double.IsInfinity x then x.ToString()
        else
            let n = floor (log10 (abs x))
            if n < -4. || n > 6. then
                let m, n =
                    match smartround digits (x / (10. ** n)) with
                    | m when abs m >= 10. -> m / 10., n + 1. //9.996 to 3 digits is 10.0
                    | m -> m, n
                let pow10 = Power(10Q, Expression.FromInt32(int n))
                let prefix =
                    if abs m = 1. then signstr m
                    else m.ToString("0." + String('#', max 0 (digits - 1))) + times
                prefix + formatExpr pow10
            else
                let q, places = smartroundEx digits x
                q.ToString("#,0." + String('#', places))

    let internal toSigDigitStringIn isLatex digits (x : float) =
        toSigDigitStringFor (expressionFormatterFor isLatex) (if isLatex then " \\times " else " × ") digits x

    /// <summary>
    /// Writes a float to the given significant digits, with no trailing zeros: 5 for 5.000 and
    /// 1.65 for 1.650. Digits left of the decimal point are always kept. Below 10^-4 or from
    /// 10^7 up the number is written as mantissa × 10^n, the mantissa to the same digits.
    /// </summary>
    let toSigDigitString digits (x : float) =
        toSigDigitStringFor fmt " × " digits x

    /// <summary>Returns true if the expression is a rational number literal.</summary>
    let isRationalNumber =
        function
        | Number _ -> true
        | _ -> false

    /// <summary>Returns true if the expression evaluates to a number (including constants, approximations, and numeric powers).</summary>
    let isNumber =
        function
        | Number _ | Constant _ | Approximation _
        | Power(Number _, Number _)
        | Power(Number _, Approximation _)
        | Power(Approximation _, Number _)
        | Power(Approximation _, Approximation _)
        | Power(Constant _, Number _)
        | Power(Number _, Constant _)
        | Power(Constant _, Approximation _)
        | Power(Approximation _, Constant _)
        | Power(Constant _, Constant _)
        | Product [ Approximation _; Constant _ ]
        | Product [ Number _; Constant _ ]
        | Product [ Constant _; Constant _ ] ->
            true
        | _ -> false

    /// <summary>Returns true if the expression is an integer literal.</summary>
    let isInteger =
        function
        | Number n when n.IsInteger -> true
        | _ -> false

    /// <summary>Returns Some(true) if the expression is a number <= 0.</summary>
    let isNegativeOrZeroNumber n =
        if isNumber n then
            n.ToFloat() |> Option.map (fun x -> x <= 0.)
        else None 

    /// <summary>Returns Some(true) if the expression is a negative number.</summary>
    let isNegativeNumber n =
        if isNumber n then
            n.ToFloat() |> Option.map (fun x -> x < 0.)
        else None

    /// <summary>Returns Some(true) if the expression has a negative leading coefficient.</summary>
    let hasNegative = function
        | Product (Number n::_) -> Some(n < 0N)
        | x -> isNegativeNumber x

    /// <summary>Real-domain evidence when unconstrained symbols may be complex.</summary>
    type internal RealDomain =
        | NonNegativeReal
        | Real
        | Unknown

    let internal strongestRealDomain asserted inferred =
        match asserted, inferred with
        | NonNegativeReal, _ | _, NonNegativeReal -> NonNegativeReal
        | Real, _ | _, Real -> Real
        | Unknown, Unknown -> Unknown

    /// <summary>Returns true if the expression is a literal that is strictly positive: a positive rational,
    /// a finite positive real approximation, e or π. A closed term that is not a literal, such as
    /// abs(ln(1)), is never admitted, because such a term can be zero.</summary>
    let internal isStrictlyPositiveLiteral = function
        | Number n -> n > 0N
        | Approximation (Approximation.Real f) -> Double.IsFinite f && f > 0.0
        | Constant Constant.E | Constant Constant.Pi -> true
        | _ -> false

    /// <summary>Classifies an expression using asserted and structural real-domain evidence.</summary>
    let rec internal classifyRealWith lookup expr =
        let rec combine acc = function
            | [] -> acc
            | t :: rest ->
                match classifyRealWith lookup t with
                | Unknown -> Unknown
                | Real -> combine Real rest
                | NonNegativeReal -> combine acc rest
        let classifyStructurally () =
            match expr with
            | Number n -> if n.IsNegative then Real else NonNegativeReal
            | Approximation (Approximation.Real f) when Double.IsFinite f ->
                if f < 0.0 then Real else NonNegativeReal
            | Constant Constant.E | Constant Constant.Pi -> NonNegativeReal
            | Function(Abs, _) -> NonNegativeReal
            | Function(Exp, arg) ->
                match classifyRealWith lookup arg with
                | Unknown -> Unknown
                | _ -> NonNegativeReal
            | Sum [] | Product [] -> Unknown
            | Sum terms | Product terms -> combine NonNegativeReal terms
            | Power(b, Number n) when n > 0N ->
                match classifyRealWith lookup b with
                | NonNegativeReal -> NonNegativeReal
                | Real when n.IsInteger ->
                    if n.Numerator.IsEven then NonNegativeReal else Real
                | _ -> Unknown
            | Power(b, Number n) when n < 0N && n.IsInteger ->
                if isStrictlyPositiveLiteral b then NonNegativeReal
                else
                    match b with
                    | Number m when not m.IsZero ->
                        if n.Numerator.IsEven then NonNegativeReal else Real
                    | Approximation (Approximation.Real f) when Double.IsFinite f && f <> 0.0 ->
                        if n.Numerator.IsEven then NonNegativeReal else Real
                    | _ -> Unknown
            | Power(b, e) when isStrictlyPositiveLiteral b && classifyRealWith lookup e <> Unknown -> NonNegativeReal
            | _ -> Unknown
        match lookup expr with
        | NonNegativeReal -> NonNegativeReal
        | asserted -> strongestRealDomain asserted (classifyStructurally ())

    /// <summary>Classifies an expression using structural real-domain evidence.</summary>
    let internal classifyReal expr = classifyRealWith (fun _ -> Unknown) expr

    let rec private isNumericTree = function
        | Number _
        | Constant Constant.E | Constant Constant.Pi | Constant Constant.I -> true
        | Approximation (Approximation.Real f) -> Double.IsFinite f
        | Approximation (Approximation.Complex c) -> Double.IsFinite c.Real && Double.IsFinite c.Imaginary
        | Sum [] | Product [] -> false
        | Sum terms | Product terms -> List.forall isNumericTree terms
        | Power(b, e) -> isNumericTree b && isNumericTree e
        | Function(_, arg) -> isNumericTree arg
        | FunctionN(_, args) -> not (List.isEmpty args) && List.forall isNumericTree args
        | _ -> false

    /// <summary>Returns true if the expression is a closed real-valued numeric expression.</summary>
    let isRealNumber expr =
        isNumericTree expr && classifyReal expr <> Unknown

    /// <summary>Checks whether an expression is provably non-negative real.</summary>
    let isCertainlyPositive expr =
        match classifyReal expr with
        | NonNegativeReal -> Some true
        | Real ->
            match expr with
            | Number n when n.IsNegative -> Some false
            | Approximation (Approximation.Real f) when Double.IsFinite f && f < 0.0 -> Some false
            | _ -> None
        | Unknown -> None

    /// <summary>Returns Some(true) if the expression is certainly non-negative real.</summary>
    let isPositive x = isCertainlyPositive x

    /// <summary>Returns Some(true) if the expression is a closed non-negative real numeric expression.</summary>
    let isPositiveNumber n =
        if isRealNumber n then isCertainlyPositive n else None

/// <summary>Utilities for rounding approximations and converting them to rationals.</summary>
module Approximation =
    /// <summary>Rounds the value of an Approximation or IntervalF to n decimal places.</summary>
    let round n = function
        | Approximation(Real r) -> Approximation(Real (round n r))
        | IntervalF i ->
            let struct(l,r) = i.Pair
            IntervalF(IntSharp.Types.Interval.FromInfSup(round n l, round n r))
        | x -> x
    /// <summary>Converts a real approximation to a rational expression.</summary>
    let toRational = function
        | Approximation (Approximation.Real r) -> Expression.FromRational (BigRational.fromFloat64 r)
        | x -> x

/// <summary>Helpers for decomposing products into constant and variable parts.</summary>
module Structure =
    /// <summary>Splits a product into constant and variable parts using a test function.</summary>
    let productToConstantsAndVarsAux test =
        function
        | Number _ as n when test n -> Some(n, [])
        | Product p ->
            let nums, vars = List.partition test p
            Some(List.fold (*) 1Q nums, vars)
        | _ -> None

    /// <summary>Splits a product into numeric constant and variable parts.</summary>
    let productToConstantsAndVars = productToConstantsAndVarsAux Expression.isNumber

    /// <summary>Splits a product into integer constant and variable parts.</summary>
    let productToIntConstantsAndVars =
        productToConstantsAndVarsAux Expression.isInteger

/// <summary>Operations on symbolic intervals (both IntervalF and Interval forms).</summary>
module Interval =
    /// <summary>Applies a float-to-float mapping to an IntSharp Interval.</summary>
    let mapFloat f (i : IntSharp.Types.Interval) =
        let struct(l,r) = i.Pair
        IntSharp.Types.Interval.FromInfSup(f l, f r)

    /// <summary>Applies a float function to an IntervalF, collapsing to a float if the result is a point interval.</summary>
    let mapF f = function
        | IntervalF i -> 
            let i' = mapFloat f i
            if i'.Infimum = i'.Supremum then
                Expression.fromFloat64 i'.Infimum
            else IntervalF i'
        | x -> x

    /// <summary>Applies an expression-level function to an Interval's endpoints.</summary>
    let map f = function
        | Interval(l, r) -> Interval(f l, f r)
        | x -> x 
    
    /// <summary>The entire real line as an interval.</summary>
    let realLine = IntervalF IntSharp.Types.Interval.Entire

    /// <summary>Creates an Interval from two expressions.</summary>
    let from a b = Interval(a,b)

    /// <summary>Returns the upper bound of an interval as an expression.</summary>
    let upper = function
        | IntervalF i -> Expression.fromFloat64 i.Supremum
        | Interval(_,u) -> u
        | x -> x

    /// <summary>Returns the lower bound of an interval as an expression.</summary>
    let lower = function
        | IntervalF i -> Expression.fromFloat64 i.Infimum
        | Interval(l,_) -> l
        | x -> x
    
///////////////////////////////////////////////
 
/// <summary>Matches a non-integer rational Number.</summary>
let (|NonIntegerRational|_|) = function
    | Number n when n.Denominator <> 1I -> Some((n.Numerator, n.Denominator))
    | _ -> None

/// <summary>Matches a Number equal to a specific rational literal.</summary>
let (|RationalLiteral|_|) r = function
    | Number n as q when n = BigRational.FromIntFraction r -> Some q
    | _ -> None

/// <summary>Matches a Number equal to a specific rational literal (unit return).</summary>
let (|IsRationalLiteral|_|) r = function
    | Number n when n = BigRational.FromIntFraction r -> Some()
    | _ -> None

/// <summary>Matches a Number equal to a specific integer literal.</summary>
let (|IntegerLiteral|_|) m = function
    | Number n as q when n.IsInteger && int n = m -> Some q
    | _ -> None

/// <summary>Matches a Number equal to a specific integer, returning its BigInteger numerator.</summary>
let (|BigIntegerEqualsRes|_|) m = function
    | Number n when n.IsInteger && int n = m -> Some (n.Numerator)
    | _ -> None

/// <summary>Matches a Number equal to a specific integer literal (unit return).</summary>
let (|IsIntegerLiteral|_|) m = function
    | Number n when n.IsInteger && int n = m -> Some()
    | _ -> None
      
/// <summary>Matches any integer Number.</summary>
let (|IsInteger|_|) = function
    | Number n as q when n.IsInteger -> Some q
    | _ -> None

/// <summary>Matches an integer Number and returns its BigInteger numerator.</summary>
let (|AsBigInteger|_|) = function
    | Number n when n.IsInteger -> Some n.Numerator
    | _ -> None

/// <summary>Matches any expression that evaluates to a number.</summary>
let (|IsNumber|_|) = function
      | e when Expression.isNumber e -> Some e
      | _ -> None

/// <summary>Matches any expression that evaluates to a real number.</summary>
let (|IsRealNumber|_|) = function
      | e when Expression.isRealNumber e -> Some e
      | _ -> None

/// <summary>Matches a real number and returns its float value.</summary>
let (|AsFloatingPoint|_|) = function
    | IsRealNumber n -> n.ToFloat()
    | _ -> None

/// <summary>Matches a square-root expression (power with exponent 1/2).</summary>
let (|SquareRoot|_|) = function
      | Power(e, n) when n = 1Q/2Q -> Some e
      | _ -> None

/// <summary>Matches a negative number expression.</summary>
let (|IsNegativeNumber|_|) = function
      | e when Expression.isNegativeNumber e = Some true -> Some e
      | _ -> None

/// <summary>Matches an expression that is certainly positive.</summary>
let (|IsPositive|_|) = function
    | e when Expression.isPositive e = Some true -> Some e
    | _ -> None

/// <summary>Matches subtraction patterns: a - b, -a + b, -4 + b, b - 4.</summary>
let (|Minus|_|) = function
      | Sum [Product [Number n; a]; b] when n = -1N -> Some (b,a)
      | Sum [a; Product [Number n; b]] when n = -1N -> Some (a,b)
      | Sum [Number n; a] when n < 0N -> Some(a, Number n)
      | _ -> None

/// <summary>Matches a division expression (where denominator != 1).</summary>
let (|Divide|_|) e =
    let den = Rational.denominator e
    if den = 1Q then None
    else Some(Rational.numerator e, den)

let (|IsLogRatio|_|) input =
     match input with
     | Function(Function.Ln, Divide(px, qx))
     | Function(Function.Log, Divide(px, qx)) -> Some(px, qx)
     | _ -> None

let (|IsRelativeEntropyTerm|_|) input =
     match input with
     | Product [px; IsLogRatio(px2, qx)] when px = px2 -> Some(px, qx)
     | Product [IsLogRatio(px, qx); px2] when px = px2 -> Some(px, qx)
     | _ -> None

/// <summary>Matches the value -1.</summary>
let (|NegativeOne|_|) = function
    | Number n when n = -1N -> Some NegativeOne
    | RealApproximation f when f = -1. -> Some NegativeOne
    | _ -> None

/// <summary>Matches the value 0.</summary>
let (|Zero|_|) = function
    | Number n when n = 0N -> Some Zero
    | _ -> None

/// <summary>Matches the value 1.</summary>
let (|One|_|) = function
    | Number n when n = 1N -> Some One
    | RealApproximation f when f = 1. -> Some One
    | _ -> None

/// <summary>Matches the value 2.</summary>
let (|Two|_|) = function
    | Number n when n = 2N -> Some Two
    | RealApproximation f when f = 2. -> Some Two
    | _ -> None

/// <summary>Matches the value 1/2.</summary>
let (|OneHalf|_|) = function
    | Number n when n = 1N/2N -> Some OneHalf
    | RealApproximation f when f = 0.5 -> Some OneHalf
    | _ -> None

/// <summary>Returns true if x is a multiple of y.</summary>
let xIsMultipleOfy y x = x % y = 0

/// <summary>Remainder of n divided by d, computed by repeated subtraction.</summary>
let inline rem n d =
    let rec loop n = if n >= d then loop (n-d) else n
    loop n

/// <summary>Greatest common measure of two BigRationals: the largest rational g such that both c and d
/// are integer multiples of g. For reduced fractions a/b and c/d this is gcd(a, c) / lcm(b, d),
/// e.g. 1/2 and 1/3 give 1/6. On integers it is the ordinary gcd. Signs are ignored, and a zero
/// argument returns the absolute value of the other.</summary>
let greatestCommonMeasure (c : BigRational) (d : BigRational) =
    let c, d = abs c, abs d
    if d = 0N then c
    elif c = 0N then d
    else
        let n = BigInteger.GreatestCommonDivisor(c.Numerator, d.Numerator)
        let m = BigInteger.GreatestCommonDivisor(c.Denominator, d.Denominator)
        BigRational.FromBigInt n / BigRational.FromBigInt (c.Denominator / m * d.Denominator)

/// <summary>Alias for Numbers.gcd2: greatest common divisor of two integer expressions.
/// Returns Undefined if either argument is not an integer; use greatestCommonMeasure for rationals.</summary>
let gcd a b = Numbers.gcd2 a b

/// <summary>Generates all prime numbers up to n using a sieve.</summary>
let primeSeive n =
    let currentList = Hashset [2..n]

    let generateMarkeds p = [
        let mutable c = 2
        while c * p <= n do
            yield (c * p)
            c <- c + 1
    ]

    let rec gen p =
        let markeds = generateMarkeds p
        let clen = currentList.Count
        currentList.ExceptWith markeds
        if clen = currentList.Count then currentList
        else
            let prime = currentList |> Seq.find (fun i -> i > p)
            gen prime
    gen 2

/// <summary>Computes the factorial of a BigInteger, checking the cancellation token periodically during long products.</summary>
let factorialWithCancellation (token: System.Threading.CancellationToken) (n: BigInteger) =
    let rec loop (i: BigInteger) (acc: BigInteger) (step: int) =
        if i > n then acc
        else
            if step &&& 255 = 0 then token.ThrowIfCancellationRequested()
            loop (i + 1I) (acc * i) (step + 1)
    loop 2I 1I 0

/// <summary>Computes the factorial of a BigInteger.</summary>
let factorial (n : BigInteger) = factorialWithCancellation System.Threading.CancellationToken.None n

/// <summary>Recursively factorizes a value by peeling off the largest factor at each step.
/// The `factor` function should return the full decomposition as a list (e.g. [x; a; b] where x = a*b).
/// The algorithm then splits on the second element (nextfactor closest to sqrt), recurses on both quotient and remainder.
/// Returns None if no factorization is possible.</summary>
let inline primefactors factor x =
    let rec loop x =
        match factor x with
        | Some [one] -> Some ([one])
        | Some [x; _] -> Some [x]
        | Some (_ :: (nextfactor :: _)) ->
            let r = x / nextfactor
            let f1, f2 = loop r, loop nextfactor 
            Option.map2 (@) f1 f2 
        | _ -> None 
    loop x

/// <summary>Enumerates all positive integer divisors of an integer expression.
/// Iterates from 1 up to sqrt(x'), yielding both `n` and `x'/n` when they divide evenly.
/// Results are sorted by descending magnitude. The `f` function maps each divisor to an output type;
/// `toint` converts the input to an integer for the iteration bound.</summary>
let inline factors toint f x =
    let x' = toint x
    let sqrtx = int (sqrt (float x'))
    [ for n in 1..sqrtx do
          let m = x' / n
          if x' % n = 0 then
              yield f n
              if m <> n then yield f m ]
    |> List.sortByDescending toint

/// <summary>Lists all integer divisors of an expression as symbolic expressions.
/// Requires the expression to be a BigInteger within int32 range (otherwise returns None).
/// The result includes both sign-flipped values (via abs) and the divisors are converted to Expression values.</summary>
let factorsExpr (e:Expression) =
    match e.ToBigInt() with 
    | None -> None 
    | Some n -> 
        if n > BigInteger(Int32.MaxValue) then None
        else e |> abs |> factors Expression.toInt Expression.FromInt32 |> Some

/// <summary>Splits a positive integer n into (outside, inside) such that n = outside^2 * inside
/// and inside is square-free when n fits in Int32; larger integers return (1I, n).</summary>
let splitIntegerSquareRoot (n : BigInteger) =
    if n <= 1I || n > BigInteger(Int32.MaxValue) then 1I, n
    else
        match primefactors (fun x -> Some(factors id id x)) (int n) with
        | None -> 1I, n
        | Some primes ->
            primes
            |> List.groupBy id
            |> List.fold (fun (outside, inside) (p, ps) ->
                let count = ps.Length
                let pBig = BigInteger p
                let outFactor = BigInteger.Pow(pBig, count / 2)
                let inFactor = if count % 2 = 1 then pBig else 1I
                outside * outFactor, inside * inFactor) (1I, 1I)

/// <summary>Groups repeated (identical) factors in a list into Power expressions.
/// e.g. [x; x; y] -> [x^2; y]. Singletons are wrapped with `seal` (typically `hold` to preserve them as-is).</summary>
let internal groupPowers seal pl =
    List.groupBy id pl
    |> List.map (fun (x, l) ->
           if l.Length = 1 then seal x
           else Power(x, Expression.FromInt32(List.length l)))

/// <summary>Splits an expression into (variableParts, numericCoefficient) and attempts prime factorization on the numeric coefficient.
/// Returns Some(vars @ primeFactors, remainingNumericCoefficient) where the coefficient is what couldn't be factored.
/// Returns None if the expression isn't a product of integer constants and vars.</summary>
let primefactorsPartial x =
    match Structure.productToIntConstantsAndVars x with
    | Some(ns, vs) -> 
        Option.map (fun factors -> vs @ factors, ns) (primefactors factorsExpr (abs ns))
    | None -> None

/// <summary>Full prime factorization pipeline: takes absolute value, factors via `factorsExpr`,
/// groups repeated primes into powers, wraps in a Product. Returns None if no factorization found.
/// Example: 12 -> Product [2^2; 3]</summary>
let primeFactorsExpr =
    abs
    >> primefactors factorsExpr
    >> Option.map (groupPowers hold >> Product)

/// <summary>Partial factorization pipeline: splits into vars + coefficient, factors only the coefficient,
/// groups repeated factors into powers, returns just the factored variable+prime parts as a Product
/// (discarding the remaining unfactorable coefficient).</summary>
let factorCoefficientExpr =
    primefactorsPartial
    >> Option.map (fst
                   >> groupPowers hold
                   >> Product)

/// <summary>Evaluates log/ln of BigInteger arguments to floating-point approximations.</summary>
let evalBigIntLog = function
    | Function(Ln, AsBigInteger x) -> ofFloat (BigInteger.Log x)
    | Function(Log, AsBigInteger x) -> ofFloat (BigInteger.Log10 x)
    | FunctionN(Log, [Number n; AsBigInteger x]) when n = 10N -> ofFloat (BigInteger.Log10 x)
    | x -> x 

/// <summary>Attempts to extract a float value from a symbolic expression (handles Number, RealNumber, infinities).</summary>
let tryNumber =
    function
    | Number n -> Some(float n)
    | IsRealNumber n -> n.ToFloat()
    | PositiveInfinity -> Some(Double.PositiveInfinity)
    | NegativeInfinity -> Some(Double.NegativeInfinity)
    | x -> Expression.toFloat x

/// <summary>Combinatorial functions: permutations, binomial coefficients, factorial and gamma approximations.</summary>
module Combinatorics =
    /// <summary>Computes the number of k-permutations of n: n! / (n-k)!.</summary>
    let permutations n k = List.fold (*) 1I [ (n - k + 1I)..n ]

    /// <summary>Computes the binomial coefficient n choose k as an expression.</summary>
    let chooseN n k =
        permutations n k / (factorial k)
        |> Expression.FromInteger

    /// <summary>Expands a Binomial expression into factorials.</summary>
    let expandChooseBinomial = function
        | Binomial(n,k) -> fac n / (fac k * fac(n - k))
        | x -> x

    /// <summary>Converts a factorial to the gamma function: n! -> Gamma(n+1).</summary>
    let factorialAsGamma = function 
        | Function(Fac, n) -> gamma(n + 1)
        | x -> x

    /// <summary>Approximates factorial using Stirling's approximation.</summary>
    let stirlingsApproximation = function
        | Function(Fac, x) ->
            sqrt(2Q * Operators.pi * x) * (x/Constants.e)**x
        | x -> x

    /// <summary>Approximates factorial using Ramanujan's approximation.</summary>
    let ramanujanFacApproximation = function
        | Function (Fac, x) -> 
            sqrt(Operators.pi) * (x/Constants.e)**x * (8 * x **3Q + 4 * x ** 2Q + x + 1/30Q) ** (1/6Q)
        | x -> x 

    /// <summary>Approximates the gamma function using Ramanujan's factorial approximation.</summary>
    let gammaApproximationRamanujan = function
        | Function (Gamma, x) -> 
            ramanujanFacApproximation (fac (x - 1Q))
        | x -> x

    /// <summary>Approximates the gamma function using Stirling's factorial approximation.</summary>
    let gammaApproximationStirling = function
        | Function (Gamma, x) -> stirlingsApproximation (fac (x - 1Q)) 
        | x -> x

    /// <summary>Approximates factorial as (x/e)^x.</summary>
    let approximateFactorial = function Function(Fac,x) -> (x/(Constants.e))**x | x -> x

    /// <summary>Approximates gamma using the factorial approximation.</summary>
    let approximateGamma = function
        | Function (Gamma, x) -> approximateFactorial (fac (x - 1Q))
        | x -> x

    /// <summary>Evaluates factorial of a BigInteger literal to an integer expression.</summary>
    let evalFactorial = function Function(Fac,AsBigInteger m) -> ofBigInteger(factorial m) | x -> x
