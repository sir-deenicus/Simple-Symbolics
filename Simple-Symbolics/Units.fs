module MathNet.Symbolics.Units

open Prelude.Common
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.Utils
open MathNet.Numerics
open NumberProperties
open Prelude.Math

/// How a unit is written. Pure notation: the magnitude of one displayed unit is
/// carried by UnitDisplayBasis.Scale and is never recovered from this tree.
[<RequireQualifiedAccess>]
type UnitDisplay =
    | One
    | Named of string
    | Product of UnitDisplay * UnitDisplay
    | Quotient of UnitDisplay * UnitDisplay
    | Power of UnitDisplay * int
    /// An unnamed scaled unit such as (2*meter). The scale is notation: the
    /// enclosing basis's Scale already includes it.
    | Scaled of Expression * UnitDisplay

/// The written unit for a selected quantity coefficient.
[<RequireQualifiedAccess>]
type QuantityNotation =
    | Display of UnitDisplay
    | Dimension of Expression

/// One displayed unit (Notation) is Scale * Dimension. A value v with
/// v.Unit = Dimension displays as the coefficient v.Quantity / Scale.
type UnitDisplayBasis =
    { Scale : Expression
      Dimension : Expression
      Notation : UnitDisplay }

type internal DisplayFormat =
    { IsLatex : bool
      FormatExpr : Expression -> string
      Space : string
      FormatSigDigit : int -> float -> string }

let internal currentDisplayFormat () =
    { IsLatex = expressionFormat = LatexFormat
      FormatExpr = fmt
      Space = space ()
      FormatSigDigit = Expression.toSigDigitString }

let internal explicitDisplayFormat isLatex =
    { IsLatex = isLatex
      FormatExpr = expressionFormatterFor isLatex
      Space = spaceFor isLatex
      FormatSigDigit = Expression.toSigDigitStringIn isLatex }

module UnitDisplay =
    // The constructors apply display identities only: x*1 = x, x/1 = x, x^0 = 1,
    // x^1 = x, x^-n = 1/x^n, (n/d)*x = (n*x)/d, (n/d)/x = n/(d*x), 1/(n/d) = d/n.
    let rec mul a b =
        match a, b with
        | UnitDisplay.One, x
        | x, UnitDisplay.One -> x
        | UnitDisplay.Quotient(n1, d1), UnitDisplay.Quotient(n2, d2) -> div (mul n1 n2) (mul d1 d2)
        | UnitDisplay.Quotient(n, d), x -> div (mul n x) d
        | x, UnitDisplay.Quotient(n, d) -> div (mul x n) d
        | _ -> UnitDisplay.Product(a, b)

    and div a b =
        match a, b with
        | x, UnitDisplay.One -> x
        | x, UnitDisplay.Quotient(UnitDisplay.One, d) -> mul x d
        | UnitDisplay.One, UnitDisplay.Quotient(n, d) -> div d n
        | UnitDisplay.Quotient(n, d), x -> div n (mul d x)
        | _ -> UnitDisplay.Quotient(a, b)

    let rec pow x n =
        match x, n with
        | _, 0
        | UnitDisplay.One, _ -> UnitDisplay.One
        | _, 1 -> x
        | _, n when n < 0 -> div UnitDisplay.One (pow x -n)
        | UnitDisplay.Power(y, m), n -> pow y (m * n)
        | _ -> UnitDisplay.Power(x, n)

    let scaled (scale : Expression) notation =
        match notation with
        | UnitDisplay.Scaled(inner, x) -> UnitDisplay.Scaled(scale * inner, x)
        | x -> UnitDisplay.Scaled(scale, x)

    /// Notation in a dimension's own symbols, e.g. meters/sec^2. None when the
    /// dimension is not a product of integer powers of symbols.
    let rec ofDimension (dimension : Expression) =
        match dimension with
        | Number n when n = 1N -> Some UnitDisplay.One
        | Identifier(Symbol s) -> Some(UnitDisplay.Named s)
        | Power(x, AsBigInteger k) when abs k <= 1000I ->
            ofDimension x |> Option.map (fun d -> pow d (int k))
        | Product factors ->
            let parts = List.map ofDimension factors
            if List.forall Option.isSome parts then
                Some(parts |> List.map Option.get |> List.reduce mul)
            else None
        | _ -> None

    let private isAtomicName (name : string) =
        name <> "" && Seq.forall (fun c -> System.Char.IsLetterOrDigit c || c = '_') name

    let private latexText (name : string) =
        let escape c =
            match c with
            | '\\' -> "\\textbackslash{}"
            | '{' | '}' | '$' | '&' | '#' | '_' | '%' -> "\\" + string c
            | '^' -> "\\^{}"
            | '~' -> "\\~{}"
            | c -> string c
        "\\text{" + (name |> Seq.map escape |> String.concat "") + "}"

    let private group isLatex text =
        if isLatex then "\\left(" + text + "\\right)" else "(" + text + ")"

    // An opaque name such as "metric ton" is grouped wherever it is an operand in infix.
    let private operandName s = if isAtomicName s then s else "(" + s + ")"

    // A scale multiplied into a unit, grouped when it binds looser than *: (a + b)*m.
    let private scaleFactor isLatex (scale : Expression) =
        let text = if isLatex then LaTeX.format scale else Infix.format scale
        match scale with
        | Sum _ -> group isLatex text
        | _ -> text

    let rec private formatInfix notation =
        let group s = "(" + s + ")"
        let name = operandName
        let factor = function
            | UnitDisplay.Named s -> name s
            | UnitDisplay.Quotient _ as x -> group (formatInfix x)
            | x -> formatInfix x
        let denominator = function
            | UnitDisplay.Named s -> name s
            | UnitDisplay.Product _
            | UnitDisplay.Quotient _ as x -> group (formatInfix x)
            | x -> formatInfix x
        let powerBase = function
            | UnitDisplay.Named s -> name s
            | UnitDisplay.One
            | UnitDisplay.Scaled _ as x -> formatInfix x
            | x -> group (formatInfix x)
        match notation with
        | UnitDisplay.One -> "1"
        | UnitDisplay.Named s -> s
        | UnitDisplay.Product(a, b) -> factor a + "*" + factor b
        | UnitDisplay.Quotient(n, d) -> factor n + "/" + denominator d
        | UnitDisplay.Power(x, n) -> powerBase x + "^" + (if n < 0 then group (string n) else string n)
        | UnitDisplay.Scaled(scale, UnitDisplay.One) -> group (Infix.format scale)
        | UnitDisplay.Scaled(scale, UnitDisplay.Named s) -> group (scaleFactor false scale + "*" + name s)
        | UnitDisplay.Scaled(scale, x) -> group (scaleFactor false scale + "*" + formatInfix x)

    let rec private formatLatex notation =
        let group s = "\\left(" + s + "\\right)"
        match notation with
        | UnitDisplay.One -> "1"
        | UnitDisplay.Named s -> if isAtomicName s then LaTeX.format (symbol s) else latexText s
        | UnitDisplay.Product(a, b) -> formatLatex a + " \\cdot " + formatLatex b
        | UnitDisplay.Quotient(n, d) -> "\\frac{" + formatLatex n + "}{" + formatLatex d + "}"
        | UnitDisplay.Power(x, n) ->
            let powerBase =
                match x with
                | UnitDisplay.Named _
                | UnitDisplay.One
                | UnitDisplay.Scaled _ -> formatLatex x
                | _ -> group (formatLatex x)
            powerBase + "^{" + string n + "}"
        | UnitDisplay.Scaled(scale, UnitDisplay.One) -> group (LaTeX.format scale)
        | UnitDisplay.Scaled(scale, x) -> group (scaleFactor true scale + " \\cdot " + formatLatex x)

    /// Unit notation as infix text, or as LaTeX when isLatex.
    let format isLatex notation =
        if isLatex then formatLatex notation else formatInfix notation

    let internal roundedCoefficientFor (spec : DisplayFormat) digits (coefficient : Expression) =
        match Expression.simplifyLite coefficient with
        | IntervalF i as c ->
            let struct(l, r) = i.Pair
            c, $"[{spec.FormatSigDigit digits l}{spec.Space}..{spec.Space}{spec.FormatSigDigit digits r}]"
        | c ->
            match Expression.toFloat c with
            | Some f ->
                ofFloat (smartround digits f), spec.FormatSigDigit digits f
            | None ->
                let shown = Rational.simplifyNumbers digits c
                shown, spec.FormatExpr shown

    /// The display rounding of Units.ToString (4 significant digits) and Units.To (3)
    /// in the requested format (LaTeX when isLatex, infix otherwise):
    /// the shown coefficient and its text.
    let roundedCoefficientIn isLatex digits (coefficient : Expression) =
        roundedCoefficientFor (explicitDisplayFormat isLatex) digits coefficient

    /// The display rounding of Units.ToString (4 significant digits) and Units.To (3):
    /// the shown coefficient and its text.
    let roundedCoefficient digits (coefficient : Expression) =
        roundedCoefficientFor (currentDisplayFormat ()) digits coefficient

    let private groupCoefficient isLatex (shown : Expression) text =
        let isQuotient = function
            | Number n -> not n.IsInteger
            | Power(_, Number n) -> n < 0N
            | _ -> false
        let grouped =
            match shown with
            | Sum _ -> true
            | _ when isLatex -> false
            | Product factors -> List.exists isQuotient factors
            | x -> isQuotient x
        if grouped then group isLatex text else text

    let internal formatQuantityFor (spec : DisplayFormat) (policy : Expression -> Expression * string) (coefficient : Expression) notation =
        match notation with
        | UnitDisplay.One -> snd (policy coefficient)
        | _ ->
            let shown, text = policy coefficient
            let unitText =
                match notation with
                | UnitDisplay.Named s when not spec.IsLatex -> operandName s
                | _ -> format spec.IsLatex notation
            groupCoefficient spec.IsLatex shown text + spec.Space + unitText

    /// Text for `coefficient` units of `notation` in the requested format (LaTeX when isLatex,
    /// infix otherwise), e.g. 2 W/sec. The caller supplies `policy` formatted for the same mode.
    let formatQuantityIn isLatex (policy : Expression -> Expression * string) (coefficient : Expression) notation =
        formatQuantityFor (explicitDisplayFormat isLatex) policy coefficient notation

    /// Text for `coefficient` units of `notation` in the current format, e.g. 2 W/sec.
    /// The coefficient is exact; `policy` gives the shown (possibly rounded) coefficient
    /// and its text. Quantities always show their coefficient, including 1;
    /// use format for a unit label alone. Dimensionless values show only the coefficient.
    let formatQuantity (policy : Expression -> Expression * string) (coefficient : Expression) notation =
        formatQuantityFor (currentDisplayFormat ()) policy coefficient notation

module UnitDisplayBasis =
    /// A scale a coefficient may be divided by: a nonzero, finite number.
    let isUsableScale = function
        | Number n -> n <> 0N
        | Approximation(Real r) -> r <> 0. && System.Double.IsFinite r
        | _ -> false

    /// The basis that naming a unit definition gives it: one `name` is
    /// quantity * dimension. An empty name or an unusable quantity gives none.
    let ofName (quantity : Expression) dimension (name : string) =
        if name = "" || not (isUsableScale quantity) then None
        else Some { Scale = quantity; Dimension = dimension; Notation = UnitDisplay.Named name }

    /// Scale 1, written in the dimension's own symbols.
    let canonical dimension =
        UnitDisplay.ofDimension dimension
        |> Option.map (fun notation -> { Scale = 1Q; Dimension = dimension; Notation = notation })

    let mul a b =
        { Scale = a.Scale * b.Scale
          Dimension = a.Dimension * b.Dimension
          Notation = UnitDisplay.mul a.Notation b.Notation }

    let div a b =
        { Scale = a.Scale / b.Scale
          Dimension = a.Dimension / b.Dimension
          Notation = UnitDisplay.div a.Notation b.Notation }

    let pow a (n : int) =
        { Scale = a.Scale ** n
          Dimension = a.Dimension ** n
          Notation = UnitDisplay.pow a.Notation n }

    let reciprocal a = div { Scale = 1Q; Dimension = 1Q; Notation = UnitDisplay.One } a

    /// The coefficient c with c * basis.Scale = quantity.
    let coefficient basis (quantity : Expression) =
        let scaled =
            match quantity with
            | Sum terms when basis.Scale <> 1Q ->
                terms |> List.fold (fun acc term -> acc + term / basis.Scale) 0Q
            | _ -> quantity / basis.Scale
        Expression.simplifyLite scaled

    let private siPrefixWords =
        [ 1000Q, "kilo"
          1_000_000Q, "mega"
          1_000_000_000Q, "giga"
          10Q ** 12, "tera"
          10Q ** 15, "peta"
          10Q ** 18, "exa" ]

    // Physical definitions of the names recognized here. None means the name may
    // occur in a compound but cannot itself acquire another prefix (e.g. kg/hr).
    // Some true uses prefix words; Some false uses SI prefix symbols.
    let private prefixUnits =
        let m, s, g = symbol "meters", symbol "sec", symbol "g"
        [ "bits", (1Q, symbol "bits", Some true)
          "bytes", (8Q, symbol "bits", Some true)
          "flop", (1Q, symbol "flop", Some true)
          "op", (1Q, symbol "flop", Some true)
          "meter", (1Q, m, Some true)
          "g", (1Q, g, Some false)
          "W", (1000Q, g * m ** 2 / s ** 3, Some false)
          "J", (1000Q, g * m ** 2 / s ** 2, Some false)
          "N", (1000Q, g * m / s ** 2, Some false)
          "sec", (1Q, s, None)
          "hr", (3600Q, s, None)
          "hrs", (3600Q, s, None)
          "kg", (1000Q, g, None) ]
        |> Map.ofList

    /// Prefix one numerator factor, only after the entire original notation has
    /// been checked against its physical scale and dimension. Unknown names and
    /// unsupported powers keep their explicit Scaled notation.
    let prefixedNotation (multiplier : Expression) basis =
        let rec meaning = function
            | UnitDisplay.One -> Some(1Q, 1Q)
            | UnitDisplay.Named name ->
                Map.tryFind name prefixUnits |> Option.map (fun (q, u, _) -> q, u)
            | UnitDisplay.Product(a, b) ->
                Option.map2 (fun (aq, au) (bq, bu) -> aq*bq, au*bu) (meaning a) (meaning b)
            | UnitDisplay.Quotient(a, b) ->
                Option.map2 (fun (aq, au) (bq, bu) -> aq/bq, au/bu) (meaning a) (meaning b)
            | UnitDisplay.Power(a, n) -> meaning a |> Option.map (fun (q, u) -> q ** n, u ** n)
            | UnitDisplay.Scaled(q, a) -> meaning a |> Option.map (fun (aq, u) -> q*aq, u)
        let rec prefix (word : string) notation =
            match notation with
            | UnitDisplay.Named name ->
                match Map.tryFind name prefixUnits with
                | Some(_, _, Some useWord) ->
                    let prefixText =
                        if useWord then word
                        elif word = "kilo" then "k"
                        else word.Substring(0, 1).ToUpperInvariant()
                    Some(UnitDisplay.Named(prefixText + name))
                | _ -> None
            | UnitDisplay.Product(a, b) ->
                prefix word a |> Option.map (fun a' -> UnitDisplay.mul a' b)
                |> Option.orElseWith (fun () -> prefix word b |> Option.map (UnitDisplay.mul a))
            | UnitDisplay.Quotient(a, b) -> prefix word a |> Option.map (fun a' -> UnitDisplay.div a' b)
            | _ -> None
        match meaning basis.Notation with
        | Some(q, u) when Expression.simplifyLite q = Expression.simplifyLite basis.Scale
                          && Expression.simplifyLite u = Expression.simplifyLite basis.Dimension ->
            siPrefixWords |> List.tryFind (fun (m, _) -> m = multiplier)
            |> Option.bind (fun (_, word) -> prefix word basis.Notation)
        | _ -> None

    /// Compatibility helper for callers requesting a single prefixed name.
    let prefixedName multiplier basis =
        match prefixedNotation multiplier basis with
        | Some(UnitDisplay.Named name) -> Some name
        | _ -> None

let rec private powUnit u exp =
    match u with
    | Product factors ->
        factors |> List.fold (fun acc f -> acc * powUnit f exp) 1Q
    | Power(baseUnit, inner) ->
        powUnit baseUnit (Expression.simplifyLite (inner * exp))
    | _ -> Expression.simplifyLite (u ** exp)

let private sqrtQuantity (q : Expression) =
    let q' = Expression.simplifyLite q
    if q' = 0Q then 0Q
    else
        let coeff, rest =
            match q' with
            | Number r -> r, 1Q
            | Product factors ->
                let coeff, rest =
                    factors
                    |> List.fold (fun (c, rs) f ->
                        match f with
                        | Number r -> c * r, rs
                        | _ -> c, f :: rs) (1N, [])
                coeff, (rest |> List.rev |> List.fold (*) 1Q)
            | _ -> 1N, q'
        if coeff.IsZero then 0Q
        else
            let sign = if coeff.IsNegative then -1Q else 1Q
            let pOut, pIn = splitIntegerSquareRoot (abs coeff.Numerator)
            let qOut, qIn = splitIntegerSquareRoot coeff.Denominator
            let outside = Expression.FromRational(BigRational.FromBigInt pOut / BigRational.FromBigInt qOut)
            let inside = sign * Expression.FromRational(BigRational.FromBigInt pIn / BigRational.FromBigInt qIn) * rest
            if inside = 1Q then outside else outside * sqrt inside

type Units(q : Expression, u : Expression, ?altUnit, ?dispAltUnit) =
    let mutable basis = UnitDisplayBasis.ofName q u (defaultArg altUnit "")
    let mutable dispaltunit = defaultArg dispAltUnit false
    new(unitname:string) = Units(1Q, symbol unitname, unitname)
    new(unitname:string, altunit:string) = Units(1Q, symbol unitname, altunit)
    static member numstr =
        function
        | Number(x) when x = 1000N -> "kilo"
        | Number(x) when x = 1000_000N -> "mega"
        | Number(x) when x = 1_000_000_000N -> "giga"
        | Number(x) when x = 1_000_000_000_000N -> "tera"
        | Number x when x = 1N -> ""
        | x -> x.ToFormattedString()

    /// A value whose display preference is `displayBasis`. The preference is kept
    /// only when its Dimension is u and its Scale is a usable divisor.
    static member internal Create(q : Expression, u : Expression, displayBasis : UnitDisplayBasis option) =
        let r = Units(q, u)
        r.DisplayBasis <- displayBasis
        r

    /// One unit of a display basis, with that basis retained for later arithmetic.
    static member FromBasis(displayBasis : UnitDisplayBasis) =
        if not (UnitDisplayBasis.isUsableScale displayBasis.Scale) then
            invalidArg "displayBasis" "The display basis must have a nonzero finite numeric scale."
        Units.Create(displayBasis.Scale, displayBasis.Dimension, Some displayBasis)

    member __.Quantity = q
    member __.Unit = u

    /// The preferred display basis, if any. It never changes Quantity * Unit.
    member __.DisplayBasis
        with get () = basis
        and internal set (b : UnitDisplayBasis option) =
            basis <- b |> Option.filter (fun b -> b.Dimension = u && UnitDisplayBasis.isUsableScale b.Scale)

    /// Legacy label. Reading gives the infix notation of exactly one of this value, e.g.
    /// km for km, (2*km) for 2*km, (a*km) for a*km, and "" without a preference. It
    /// divides only by the stored preferred Scale, so symbolic and zero quantities are
    /// described too; that does not make them conversion targets (see BasisOfOne).
    /// Setting names this value's current magnitude with an opaque name; "" clears
    /// the preference.
    member t.AltUnit
        with get () =
            match basis with
            | None -> ""
            | Some preferred ->
                let notation =
                    match UnitDisplayBasis.coefficient preferred q with
                    | Number n when n = 1N -> preferred.Notation
                    | Approximation(Real r) when r = 1.0 -> preferred.Notation
                    | ratio ->
                        UnitDisplayBasis.prefixedNotation ratio preferred
                        |> Option.defaultWith (fun () ->
                            UnitDisplay.scaled ratio preferred.Notation)
                UnitDisplay.format false notation
        and set (name : string) = basis <- UnitDisplayBasis.ofName q u name

    /// The unit of this value in the current format, without its quantity: "a plain number"
    /// when dimensionless, even with a preference such as km/m; else the preferred notation,
    /// such as kg for 3 kg, or the dimension when there is no preference.
    member __.UnitLabel =
        if u = 1Q then "a plain number"
        else
            match basis with
            | Some preferred -> UnitDisplay.format (expressionFormat = LatexFormat) preferred.Notation
            | None -> u.ToFormattedString()

    member __.DisplayWithAltUnit
        with get () = dispaltunit
        and  set t = dispaltunit <- t

    member t.GetAltString() = sprintf "%s %s" (u.ToFormattedString()) t.AltUnit

    member __.Reciprocal (u:Units) =
        Units.Create(Rational.reciprocal u.Quantity, Rational.reciprocal u.Unit,
                     u.DisplayBasis |> Option.map UnitDisplayBasis.reciprocal)

    member u.ToQuantity u2 = Units.ToUnitQuantity(u, u2)

    static member Zero = Units(0Q, 0Q)

    /// A basis whose one displayed unit is exactly x's magnitude: x's preference when
    /// its Scale is x.Quantity, else the prefixed name when one applies (megabytes),
    /// else a Scaled label over the preferred (or canonical) notation. None when
    /// x.Quantity is not a usable scale.
    static member BasisOfOne(x : Units) =
        if not (UnitDisplayBasis.isUsableScale x.Quantity) then None
        else
            x.DisplayBasis
            |> Option.orElseWith (fun () -> UnitDisplayBasis.canonical x.Unit)
            |> Option.map (fun preferred ->
                match UnitDisplayBasis.coefficient preferred x.Quantity with
                | Number n when n = 1N -> preferred
                | Approximation(Real r) when r = 1.0 -> preferred
                | ratio ->
                    let notation =
                        match UnitDisplayBasis.prefixedNotation ratio preferred with
                        | Some notation -> notation
                        | None -> UnitDisplay.scaled ratio preferred.Notation
                    { preferred with Scale = x.Quantity; Notation = notation })

    /// Combines the operands' display bases with `op`. An operand without a preference
    /// contributes its canonical basis; two operands without preferences give none.
    static member internal ComposeBases(op, a : Units, b : Units) =
        match a.DisplayBasis, b.DisplayBasis with
        | None, None -> None
        | pa, pb ->
            let orCanonical p (x : Units) = p |> Option.orElseWith (fun () -> UnitDisplayBasis.canonical x.Unit)
            Option.map2 op (orCanonical pa a) (orCanonical pb b)

    static member (+) (a : Units, b : Units) =
        if a.Unit = b.Unit then
            Units.Create(a.Quantity + b.Quantity, a.Unit, a.DisplayBasis |> Option.orElse b.DisplayBasis)
        elif b.Unit = 0Q then Units.Create(a.Quantity, a.Unit, a.DisplayBasis)
        elif a.Unit = 0Q then Units.Create(b.Quantity, b.Unit, b.DisplayBasis)
        else failwith $"Units don't match {a.UnitLabel}, {b.UnitLabel}"
    static member (+) (a : Units, b : int) = a + Units(ofInteger b, 1Q, "")
    static member (+) (a : int, b:Units) = Units(ofInteger a, 1Q, "") + b

    static member (~-) (a : Units) = Units.Create(-a.Quantity, a.Unit, a.DisplayBasis)
    static member (-) (a : Units, b : Units) = a + -1 * b
    static member (-) (a : Units, b : int) = a - Units(ofInteger b, 1Q, "")
    static member (-) (a : int, b:Units) = Units(ofInteger a, 1Q, "") - b
    static member (*) (a : Units, b : Units) =
        Units.Create
            (a.Quantity * b.Quantity, a.Unit * b.Unit,
                Units.ComposeBases(UnitDisplayBasis.mul, a, b))

    static member (*) (a : Units, b : Expression) =
        Units.Create(a.Quantity * b, a.Unit, a.DisplayBasis)

    static member (*) (a : Units, b : int) =
        Units.Create(a.Quantity * b, a.Unit, a.DisplayBasis)

    static member (*) (a : Expression, b : Units) =
        Units.Create(a * b.Quantity, b.Unit, b.DisplayBasis)

    static member (*) (a : float, b : Units) = ofFloat a * b

    static member (*) (a : int, b : Units) = Expression.FromInt32 a * b

    static member (*) (a : Units, b : float) =
        Units.Create(a.Quantity * ofFloat b, a.Unit, a.DisplayBasis)

    static member Abs(a : Units) = Units.Create(abs a.Quantity, a.Unit, a.DisplayBasis)

    static member Sqrt(x : Units) =
        Units(sqrtQuantity x.Quantity, powUnit x.Unit (1Q / 2Q))

    /// Rounds the retained-basis coefficient, or the physical scalar when dimensionless.
    static member Round(places : int, x : Units) =
        let basis = if x.Unit = 1Q then None else x.DisplayBasis
        let coefficient =
            basis |> Option.map (fun b -> UnitDisplayBasis.coefficient b x.Quantity)
            |> Option.defaultValue x.Quantity
        let rounded = Rational.round(coefficient, places)
        let quantity =
            basis |> Option.map (fun b -> rounded * b.Scale)
            |> Option.defaultValue rounded
        Units.Create(quantity, x.Unit, basis)

    static member Pow(a : Units, b : int) =
        Units.Create(a.Quantity ** b, a.Unit ** b, a.DisplayBasis |> Option.map (fun p -> UnitDisplayBasis.pow p b))

    static member Pow(a : Units, b : Expression) =
        let b' = Expression.simplifyLite b
        let displayBasis =
            match b' with
            | AsBigInteger n when abs n <= 1000I ->
                a.DisplayBasis |> Option.map (fun p -> UnitDisplayBasis.pow p (int n))
            | _ -> None
        Units.Create(Expression.simplifyLite (a.Quantity ** b'), powUnit a.Unit b', displayBasis)
    static member (/) (a : Units, b : Expression) =
        Units.Create(a.Quantity / b, a.Unit, a.DisplayBasis)
    static member (/) (a : Units, b : Units) =
        Units.Create
            (a.Quantity / b.Quantity, a.Unit / b.Unit,
                Units.ComposeBases(UnitDisplayBasis.div, a, b))
    static member (/) (a : Expression, b : Units) =
        Units.Create(a / b.Quantity, 1 / b.Unit, b.DisplayBasis |> Option.map UnitDisplayBasis.reciprocal)

    /// a written as a count of b, e.g. 27 km/hr, rounded to 3 significant digits.
    /// None when the dimensions differ or b's magnitude is not a usable scale
    /// (zero or symbolic): no other unit is substituted for the requested one.
    static member To(a : Units, b : Units) =
        if a.Unit <> b.Unit || not (UnitDisplayBasis.isUsableScale b.Quantity) then None
        else
            match Units.BasisOfOne b with
            | Some target ->
                let coefficient = UnitDisplayBasis.coefficient target a.Quantity
                Some(UnitDisplay.formatQuantity (UnitDisplay.roundedCoefficient 3) coefficient target.Notation)
            | None ->
                // b's dimension has no notation, e.g. meters^(1/2): the legacy label.
                let altunit = Units.numstr b.Quantity + " " + b.Unit.ToFormattedString()
                let _, qstr = UnitDisplay.roundedCoefficient 3 (a / b).Quantity
                Some(sprintf "%s%s%s" qstr (space()) altunit)

    static member ToUnitQuantity(a : Units, b : Units) =
        if a.Unit = b.Unit then
            Some((a / b).Quantity)
        else None

    override t.ToString() =
        match basis with
        | Some preferred when dispaltunit ->
            UnitDisplay.formatQuantity (UnitDisplay.roundedCoefficient 4)
                (UnitDisplayBasis.coefficient preferred t.Quantity) preferred.Notation
        | _ ->
        let q = Expression.simplifyLite t.Quantity
        match q with
        | IntervalF i ->
            let struct(l,r) = i.Pair
            let qstrl = Expression.toSigDigitString 4 l
            let qstrr = Expression.toSigDigitString 4 r
            let unitstr = if t.Unit = 1Q then "" else  " " + t.Unit.ToFormattedString()
            $"[{qstrl}{unitstr}..{qstrr}{unitstr}]"
        | _ ->
            match q.ToFloat() with
            | Some f ->
                let qstr = Expression.toSigDigitString 4 f
                if t.Unit = 1Q then qstr
                else sprintf "%s%s%s" qstr (space()) (t.Unit.ToFormattedString())
            | _ ->
                let qstr = (Rational.simplifyNumbers 4 q).ToFormattedString()
                if t.Unit = 1Q then qstr
                else sprintf "%s%s%s" qstr (space()) (t.Unit.ToFormattedString())

let setAlt alt (u : Units) =
    u.AltUnit <- alt
    u

/// A new value equal to u under its own display name; u keeps its name.
let withAlt alt (u : Units) = Units(u.Quantity, u.Unit, alt)

let U = Units

let items = U"items" |> setAlt "items"
let item = items

let unitless = Units(1Q, 1Q, "")
let percent = 0.01
let pico = Expression.FromRational(1N / 1_000_000_000_000N)
let nano = Expression.FromRational(1N / 1_000_000_000N)
let micro = Expression.FromRational(1N / 1_000_000N)
let milli = Expression.FromRational(1N / 1000N)
let centi = Expression.FromRational(1N / 100N)
let kilo = 1000Q
let mega = 1_000_000Q
let giga = 1_000_000_000Q
let tera = 10Q ** 12
let peta = 10Q ** 15
let exa = 10Q ** 18
let zetta = 10Q ** 21
let hundred = 100Q
let thousand = kilo
let million = mega
let billion = giga
let trillion = tera
let quadrillion = peta
let quintillion = 1000 * quadrillion
let sextillion = 1000 * quintillion
let septillion = 1000 * sextillion
let octillion = 1000 * septillion
let nonillion = 1000 * octillion
let decillion = 1000 * nonillion
//----------Temperature----------
let K = Units(1Q, symbol "K", "K")
//----------Mass----------
let gram = Units(1Q, Operators.symbol "g", "g")
let kg = kilo * gram |> setAlt "kg"

let lb = 45359237Q / 100000000Q * kg |> setAlt "lb" // exactly 0.45359237 kg
let ounces = 1/16Q * lb |> setAlt "oz"
let oz = ounces
let ton = 1000 * kg |> setAlt "metric ton"
//----------Lengths----------
let meter = Units(1Q, Operators.symbol "meters", "meter")
let km = kilo * meter |> setAlt "km"
let cm = centi * meter |> setAlt "cm"
let ft = 381Q / 1250Q * meter |> setAlt "ft" // exactly 0.3048 m
let mile = 5280 * ft |> setAlt "mile" // exactly 1609.344 m
let yard = 3 * ft |> setAlt "yards"
let inches = 1Q/12Q * ft |> setAlt "inches"
// IAU 2012: exactly 149597870700 m.
let au = 149597870700Q * meter |> setAlt "AU"
// IAU 2015: 648000/pi au. The ratio is irrational, so it is one float.
let parsec = 648000.0 / System.Math.PI * au |> setAlt "parsec"
// IAU: the speed of light times the Julian year (365.25 days),
// 299792458 m/s * 31557600 s, exactly.
let ly = 9460730472580800Q * meter |> setAlt "light year"
let mm = milli * meter |> setAlt "mm"

let liter = 1000 * cm ** 3 |> setAlt "L"
// The US liquid gallon is exactly 231 cubic inches; the smaller US measures
// are exact fractions of it.
let gallon = 231 * inches ** 3 |> setAlt "gallons"
let cups = gallon / 16Q |> setAlt "cups"
let floz = cups / 8Q |> setAlt "floz"
let tsp = cups / 48Q |> setAlt "teaspoons"
let tbsp = cups / 16Q |> setAlt "tablespoons"
let ml = milli * liter |> setAlt "milli-liters"

//----------Time
let sec = Units(1Q, Operators.symbol "sec", "sec")
let minute = 60Q * sec |> setAlt "minute"
let minutes = minute |> withAlt "minutes"
let hr = 60Q * minute |> setAlt "hr"
let hrs = hr |> withAlt "hrs"
let days = 24Q * hr |> setAlt "days"
let day = days |> withAlt "day"
let weeks = 7Q * days |> setAlt "weeks"
// The year is the mean Gregorian year (the 400-year calendar cycle has 146097
// days) and the month is one twelfth of it. Both are exact rationals. The
// Julian year (365.25 days) is a different definition, not an alias of year.
let years = (146097Q / 400Q) * days |> setAlt "years"
let year = years |> withAlt "year"
let month = years / 12Q |> setAlt "month"
let months = month |> withAlt "months"
//----------
let N = kg * meter / sec ** 2 |> setAlt "N"

let J = kg * meter ** 2 * sec ** -2 |> setAlt "J"
let kJ = (J * 1000Q) |> setAlt "kJ"
let calorie = 523Q / 125Q * J |> setAlt "calorie" // thermochemical, exactly 4.184 J
let food_calorie = kilo * calorie |> setAlt "food calorie"
let btu = 1055.06 * J  |> setAlt "btu"
let eV = 1602176634Q / 10Q ** 28 * J |> setAlt "eV" // exactly 1.602176634e-19 J (SI 2019)

let W = (J / sec) |> setAlt "W"
let watts = W |> setAlt "W"
let kW = (W * 1000Q) |> setAlt "kW"

let kWh = (kW * hr) |> setAlt "kWh"
let kgoe = 1163Q / 100Q * kWh |> setAlt "kg of oil equivalent" // 41.868 MJ by convention
let mtoe = billion * kgoe |> setAlt "megaton of oil equivalent"

let amps = Units(1Q, Operators.symbol "Amps", "Amps")
let amp = amps |> withAlt "amp"
let C = amps * sec |> setAlt "coulombs"
let volt = J / C |> setAlt "volt"
let volts = volt |> withAlt "volts"
//----------
let bits = Units(1Q, Operators.symbol "bits", "bits")
let bytes = 8Q * bits |> setAlt "bytes"
let gigabytes = giga * bytes |> setAlt "gigabytes"
let bp = 2 * bits |> setAlt "base pairs"
let humanBasePairs = 3_234_830_000Q * bp

let flop = Units(1Q, Operators.symbol "flop", "flop")
let exafloatops = exa * flop |> setAlt "exaflop"
let terafloatops = tera * flop |> setAlt "teraflop"

let flops = flop / sec
let gigaflops = (giga * flop |> setAlt "gigaflop") / sec
let teraflops = (tera * flop |> setAlt "teraflop") / sec

// One op counts as one flop: both measure the flop dimension.
let ops = Units(1Q, Operators.symbol "flop", "op")
let exaops = exa * ops |> setAlt "exaop"
let teraops = tera * ops |> setAlt "teraop"

let opspersec = ops / sec
let gigaopspersec = giga * opspersec
let teraopspersec = tera * opspersec
//==============

//==============


//============

let usd = Units("USD")

//=============
let integrateWith (integral:Expression->Expression) (dx:Units) (fx : Units) =
    Units.Create(integral fx.Quantity, fx.Unit, fx.DisplayBasis) * dx

let differentiate (dy : Units) (dx : Units) =
    Units.Create
        (Calculus.differentiate dy.Quantity dx.Quantity, dx.Unit / dy.Unit,
            Units.ComposeBases(UnitDisplayBasis.div, dx, dy))

let units =
    [   W, "Power"
        kW, "Power"
        mega * W |> setAlt "megawatts", "Power"
        giga * W |> setAlt "gigawatts", "Power"
        tera * W |> setAlt "terawatts", "Power"
        J, "Energy"
        kJ, "Energy"
        mega * J |> setAlt "megajoules", "Energy"
        giga * J |> setAlt "gigajoules", "Energy"
        kWh, "Energy"
        amps * hr |> setAlt "amp hours", "Charge"
        terafloatops, "computation"
        peta * flop  |> setAlt "petaflop", "computation"
        exafloatops, "computation"
        flop, "computation"
        N, "Force"
        K, "Temperature"
        W / meter ** 2, "Energy flux"
        W / cm ** 2, "Energy flux"
        bits, "information"
        kilo * bits |> setAlt "kilobits", "information"
        bytes, "information"
        kilo * bytes |> setAlt "kilobytes", "information"
        mega * bytes |> setAlt "megabytes", "information"
        gigabytes, "information"
        tera * bytes |> setAlt "terabytes", "information"
        flops, "flop/s"
        gigaflops, "flop/s"
        teraflops, "flop/s"
        (peta * flop |> setAlt "petaflop") / sec, "flop/s"
        ml, "volume"
        liter, "volume"
        meter ** 3, "volume"
        meter / sec, "velocity"
        meter / sec ** 2, "Acceleration"
        minute, "Time"
        hr, "Time"
        years, "Time"
        weeks, "Time"
        months, "Time"
        days, "Time"
        sec, "Time"
        gram, "mass"
        kg, "mass"
        ton, "mass"
        kilo * ton |> setAlt "kiloton", "mass"
        mega * ton |> setAlt "megaton", "mass"
        mm, "length"
        cm, "length"
        meter, "length"
        km, "length" ]

let unitsmap = Dict.ofSeq (List.map swap units)

let unitsName = Dict.ofSeq (List.map (fun (u:Units,s) -> u.Unit, s) units)

let private trylookupUnitFor (sep : string) e =
    match unitsName.TryFind e with
    | None ->
        match unitsName.TryFind (1 / e) with
        | None -> "" | Some s -> "Inverse" + sep + s
    | Some s -> s

let trylookupUnit e = trylookupUnitFor (space ()) e

let private similarUnitCandidates (unitExpr : Units) =
    // Preserve registry order and all scale variants for structural selection.
    [ for (u, s) in units do
          yield '*', s, unitExpr.Unit * Rational.reciprocal u.Unit, u
          yield '/', s, unitExpr.Unit * u.Unit, u ]

let mostSimilarUnit (unitExpr : Units) =
    similarUnitCandidates unitExpr
    |> List.map (fun (opChar, s, residual, target) ->
        let label =
            if opChar = '*' then sprintf "%s * %s" (fmt residual) target.AltUnit
            else sprintf "%s/%s" (fmt residual) target.AltUnit
        string opChar + " " + s, residual, target, label, Structure.size residual)

let toUnitQuantity (b : Units) (a : Units) =
    if a.Unit = b.Unit then
        Some((a / b).Quantity)
    else None

let toUnitQuantityValue (a : Units) (b : Units) =
    toUnitQuantity a b |> Option.get

let getUnitQuantity (u:Units) = u.Quantity

let tounits = toUnitQuantityValue

let toUnitsN units x =
    let rec iterate x converted = function
        | [] -> List.rev converted
        | u::us ->
            let M = tounits u x
            let f = Expression.forceToFloat M

            let majorQ = ofFloat (floorf f)
            let minor = ofFloat (f - floorf f) * u

            iterate minor ((majorQ, u.AltUnit)::converted) us
    iterate x [] units

let toUnits2 major minor x = toUnitsN [major;minor] x

let private moneyCoefficientFor (sep : string) dimension (otherwise : Expression -> Expression * string) =
    if not (containsVar usd.Unit (Rational.numerator dimension)) then otherwise
    else
        fun coefficient ->
            match Expression.toFloat coefficient with
            // numberToEnglish names magnitudes from a million up and gives digits below that.
            | Some f when abs f >= 1e6 ->
                // Words are decimals, so the shown value is the float, which is never parenthesized.
                ofFloat f, (if f < 0.0 then "-" else "") + (numberToEnglish 2 (abs f)).Replace(" ", sep)
            | _ -> otherwise coefficient

/// A UnitDisplay.formatQuantity policy for a coefficient of `dimension` in the requested format
/// (LaTeX when isLatex, infix otherwise). A count of money, whose dimension has money in its
/// numerator, reads in words from a million up, as an amount of money alone does:
/// 14,870,000 USD/year is 14.87 million USD/year. Every other coefficient takes `otherwise`.
let moneyCoefficientIn isLatex dimension (otherwise : Expression -> Expression * string) =
    moneyCoefficientFor (spaceFor isLatex) dimension otherwise

/// A UnitDisplay.formatQuantity policy for a coefficient of `dimension`. A count of money, whose
/// dimension has money in its numerator, reads in words from a million up, as an amount of money
/// alone does: 14,870,000 USD/year is 14.87 million USD/year. Every other coefficient takes `otherwise`.
let moneyCoefficient dimension (otherwise : Expression -> Expression * string) =
    moneyCoefficientFor (space ()) dimension otherwise

let private simplifyUnitDescFor (spec : DisplayFormat) suppressDesc numsimplify (u : Units) =
    let shown = moneyCoefficientFor spec.Space u.Unit (fun c -> let s = numsimplify c in s, spec.FormatExpr s)
    let render basis =
        UnitDisplay.formatQuantityFor spec shown
            (UnitDisplayBasis.coefficient basis u.Quantity) basis.Notation
    let basic () =
        match (if u.DisplayWithAltUnit then u.DisplayBasis else None)
              |> Option.orElseWith (fun () -> UnitDisplayBasis.canonical u.Unit) with
        | Some basis -> render basis
        | None ->
            // Noninteger powers are outside the display grammar; retain the
            // dimension expression without applying another numeric policy.
            UnitDisplay.formatQuantityFor spec shown u.Quantity UnitDisplay.One
            + spec.Space + spec.FormatExpr u.Unit

    // An amount of money shows its cents below a million and reads in words from a million up.
    // Rational.tryToEnglish keeps only three significant digits below a million, so it serves the words.
    let fmtAmount (e : Expression) =
        let e' = Expression.simplifyLite e
        match Expression.toFloat e' with
        | Some f when abs f < 1e6 -> f.ToString("N2", System.Globalization.CultureInfo.InvariantCulture)
        | _ ->
            match Rational.tryToEnglish 2 e' with
            | Some words -> words.Replace(" ", spec.Space)
            | None -> spec.FormatExpr (numsimplify e')

    if u.Unit = usd.Unit then
        let amount = tounits usd u
        let negative =
            match Expression.simplifyLite amount with
            | Number n -> n.IsNegative
            | Approximation (Real n) -> n < 0.0
            | _ -> false
        let currencySign = if spec.IsLatex then "\\$" else "$"
        let formatted =
            if negative then "-" + currencySign + fmtAmount (-amount)
            else currencySign + fmtAmount amount
        formatted + if suppressDesc then "" else spec.Space + "(Currency)"
    else
        let registered =
            similarUnitCandidates u
            |> List.choose (fun (opChar, kind, dimension, target) ->
                match UnitDisplayBasis.canonical (Expression.simplifyLite dimension), Units.BasisOfOne target with
                | Some residual, Some named ->
                    let basis =
                        if opChar = '*' then UnitDisplayBasis.mul named residual
                        else UnitDisplayBasis.div residual named
                    if basis.Dimension <> u.Unit then None
                    else
                        let description =
                            if dimension = 1Q && opChar = '*' then kind
                            else
                                let desc = trylookupUnitFor spec.Space dimension
                                if desc = "" then "" else desc + spec.Space + string opChar + " " + kind
                        Some(basis, residual.Notation, description)
                | _ -> None)
        // Only registered derived names hide base dimensions. Unknown names and
        // base-unit aliases still count as visible residual factors in preferences.
        let derivedNames =
            units |> List.choose (fun (value, _) ->
                match value.Unit, value.DisplayBasis with
                | Identifier _, _ -> None
                | _, Some { Notation = UnitDisplay.Named name } -> Some name
                | _ -> None) |> Set.ofList
        let rec residualPowers exponent notation =
            match notation with
            | UnitDisplay.One -> []
            | UnitDisplay.Named name -> [name, exponent]
            | UnitDisplay.Product(a, b) -> residualPowers exponent a @ residualPowers exponent b
            | UnitDisplay.Quotient(a, b) -> residualPowers exponent a @ residualPowers -exponent b
            | UnitDisplay.Power(a, n) -> residualPowers (exponent * n) a
            | UnitDisplay.Scaled(_, a) -> residualPowers exponent a
        let residualSize ignoreDerived notation =
            residualPowers 1 notation
            |> List.filter (fun (name, _) -> not ignoreDerived || not (Set.contains name derivedNames))
            |> List.groupBy fst
            |> List.map (snd >> List.sumBy snd)
            |> List.filter ((<>) 0)
            |> fun powers -> powers.Length, List.sumBy abs powers
        let rec complexity = function
            | UnitDisplay.One -> 0
            | UnitDisplay.Named _ -> 1
            | UnitDisplay.Product(a,b) | UnitDisplay.Quotient(a,b) -> 1 + complexity a + complexity b
            | UnitDisplay.Power(a,_) | UnitDisplay.Scaled(_,a) -> 1 + complexity a
        let score order (basis, residual, _, preferred) =
            let count, powers = residualSize preferred residual
            let coefficient = UnitDisplayBasis.coefficient basis u.Quantity
            let scalePenalty =
                let rank magnitude =
                    if magnitude < 1N then 1, 1N / magnitude
                    elif magnitude >= 1000N then 1, magnitude / 1000N
                    else 0, magnitude
                match coefficient with
                | Number n when n <> 0N -> rank (abs n)
                | Approximation(Real r) when System.Double.IsFinite r && r <> 0. ->
                    // Compare the represented float exactly; never round for selection.
                    rank (BigRational.fromFloat64 (abs r))
                | _ -> 0, 0N
            count, powers, complexity basis.Notation, scalePenalty,
            (Infix.format coefficient).Length + (UnitDisplay.format false basis.Notation).Length, order
        let candidates =
            [ if u.Unit <> 1Q then
                  for basis, residual, desc in registered do
                      yield basis, residual, desc, false
              match UnitDisplayBasis.canonical u.Unit with
              | Some basis -> yield basis, basis.Notation, "", false
              | None -> ()
              match u.DisplayBasis with
              | Some basis when basis.Dimension = u.Unit ->
                  yield basis, basis.Notation, trylookupUnitFor spec.Space u.Unit, true
              | _ -> () ]
        match candidates with
        | [] -> basic ()
        | _ ->
            let basis, _, description, _ =
                candidates |> List.mapi (fun i candidate -> score i candidate, candidate)
                |> List.minBy fst |> snd
            render basis + (if suppressDesc || description = "" then "" else spec.Space + "(" + description + ")")

let simplifyUnitDescAux suppressDesc numsimplify (u : Units) =
    simplifyUnitDescFor (currentDisplayFormat ()) suppressDesc numsimplify u

/// Describes a quantity in the best-fitting registered unit in the requested format
/// (LaTeX when isLatex, infix otherwise), its number to 4 significant digits.
let simplifyUnitDescIn isLatex (u : Units) =
    simplifyUnitDescFor (explicitDisplayFormat isLatex) false (fun c -> Rational.round(c, sigDigits = 4)) u

/// Describes a quantity in the best-fitting registered unit, its number to 4 significant digits.
let simplifyUnitDesc (u : Units) =
    simplifyUnitDescAux false (fun c -> Rational.round(c, sigDigits = 4)) u

/// Returns the retained display basis for formatting `u`, if any.
/// A dimensionless value keeps a named dimensionless basis (such as `deg`),
/// while dropping `UnitDisplay.One` and cancelled quotients (such as `m/m` or `cm/m`).
let retainedDisplayBasis (u : Units) =
    let rec hasQuotient = function
        | UnitDisplay.Quotient _ -> true
        | UnitDisplay.Product(a, b) -> hasQuotient a || hasQuotient b
        | UnitDisplay.Power(a, _) | UnitDisplay.Scaled(_, a) -> hasQuotient a
        | UnitDisplay.One | UnitDisplay.Named _ -> false
    u.DisplayBasis
    |> Option.filter (fun b ->
        b.Dimension = u.Unit
        && b.Notation <> UnitDisplay.One
        && (u.Unit <> 1Q || not (hasQuotient b.Notation)))

/// The exact count and notation in the retained or canonical display basis.
let quantityDisplayParts (u : Units) =
    let basis =
        retainedDisplayBasis u
        |> Option.orElseWith (fun () ->
            if u.Unit = 1Q then None else UnitDisplayBasis.canonical u.Unit)
    match basis with
    | Some b -> UnitDisplayBasis.coefficient b u.Quantity, QuantityNotation.Display b.Notation
    | None when u.Unit = 1Q -> u.Quantity, QuantityNotation.Display UnitDisplay.One
    | None -> u.Quantity, QuantityNotation.Dimension u.Unit

let private formatQuantityNotationFor (spec : DisplayFormat) policy coefficient = function
    | QuantityNotation.Display notation -> UnitDisplay.formatQuantityFor spec policy coefficient notation
    | QuantityNotation.Dimension dimension ->
        snd (policy coefficient) + spec.Space + spec.FormatExpr dimension

/// Formats a selected count and notation in the requested format (LaTeX when isLatex,
/// infix otherwise) using the supplied coefficient policy.
let formatQuantityNotationIn isLatex policy coefficient notation =
    formatQuantityNotationFor (explicitDisplayFormat isLatex) policy coefficient notation

/// Formats a selected count and notation using the supplied coefficient policy.
let formatQuantityNotation policy coefficient notation =
    formatQuantityNotationFor (currentDisplayFormat ()) policy coefficient notation

/// Formats `u` using `policy` in its retained or canonical basis, including named dimensionless bases.
let formatQuantityWith policy u =
    let coefficient, notation = quantityDisplayParts u
    formatQuantityNotation policy coefficient notation

let replace (defs : seq<Expression * Units>) e =
    let env =
        defs
        |> Seq.choose (function
            | Identifier(Symbol name), u -> Some(name, u)
            | _ -> None)
        |> Map.ofSeq

    let removeBound env = function
        | Identifier(Symbol name) -> Map.remove name env
        | _ -> env

    let isDimensionless (u : Units) = u.Unit = 1Q

    let requireDimensionless fnName (u : Units) =
        if isDimensionless u then u.Quantity
        else failwith $"{fnName} requires a dimensionless argument, got {u.UnitLabel}"

    let chooseMinMax mf (args : Units list) =
        let pick key list =
            match mf with
            | Min -> List.minBy key list
            | _ -> List.maxBy key list
        match args with
        | [] -> Units(FunctionN(mf, []), 1Q)
        | first :: rest ->
            match rest |> List.tryFind (fun u -> u.Unit <> first.Unit) with
            | Some mismatch -> failwith $"Units don't match {first.UnitLabel}, {mismatch.UnitLabel}"
            | None ->
                let exactRational (u : Units) =
                    match u.Quantity with
                    | Number q -> Some(u, q)
                    | _ -> None
                let finiteReal (u : Units) =
                    match Expression.toFloat u.Quantity with
                    | Some r when System.Double.IsFinite r -> Some(u, r)
                    | _ -> None
                let rationals = args |> List.choose exactRational
                if rationals.Length = args.Length then
                    rationals |> pick snd |> fst
                else
                    let reals = args |> List.choose finiteReal
                    if reals.Length = args.Length then
                        reals |> pick snd |> fst
                    else
                        Units(FunctionN(mf, args |> List.map (fun u -> u.Quantity)), first.Unit)

    let rec replaceLoop env =
        function
        | Identifier(Symbol name) as v ->
            match Map.tryFind name env with
            | Some u -> u
            | None -> Units(v, 1Q)
        | Number _
        | Approximation _
        | Constant _
        | Undefined
        | ComplexInfinity
        | PositiveInfinity
        | NegativeInfinity
        | IntervalF _
        | Parameter _ as atom -> Units(atom, 1Q)
        | Sum [] -> Units(0Q, 1Q)
        | Sum l -> l |> List.map (replaceLoop env) |> List.reduce (+)
        | Product [] -> Units(1Q, 1Q)
        | Product l -> l |> List.map (replaceLoop env) |> List.reduce (*)
        | Power(x, p) ->
            let x' = replaceLoop env x
            let p' = replaceLoop env p
            if not (isDimensionless p') then
                failwith $"Exponent must be dimensionless, got {p'.UnitLabel}"
            let pExpr = Expression.simplifyLite p'.Quantity
            if not (isDimensionless x') then
                match pExpr with
                | Number _ -> ()
                | Approximation(Real r) when System.Double.IsFinite r -> ()
                | _ -> failwith $"Exponent of {x'.UnitLabel} must be numeric, got {Infix.format pExpr}"
            if pExpr = 1Q/2Q then Units.Sqrt x' else Units.Pow(x', pExpr)
        | Function(Abs, arg) -> Units.Abs (replaceLoop env arg)
        | Function(fn, arg) ->
            let q = replaceLoop env arg |> requireDimensionless ((string fn).ToLowerInvariant())
            Units(Operators.apply fn q, 1Q)
        | FunctionN((Min | Max) as mf, l) -> l |> List.map (replaceLoop env) |> chooseMinMax mf
        | FunctionN((Derivative | PartialDerivative | Integral | SumOver | ProductOver) as fn, body :: boundVar :: rest) ->
            let fnName = (string fn).ToLowerInvariant()
            let body' = replaceLoop (removeBound env boundVar) body |> requireDimensionless fnName
            let rest' = rest |> List.map (replaceLoop env >> requireDimensionless fnName)
            Units(FunctionN(fn, body' :: boundVar :: rest'), 1Q)
        | FunctionN(Limit, [var; lim; body]) ->
            let lim' = replaceLoop env lim |> requireDimensionless "limit"
            let body' = replaceLoop (removeBound env var) body |> requireDimensionless "limit"
            Units(FunctionN(Limit, [var; lim'; body']), 1Q)
        | FunctionN(Func, [name; arg]) ->
            let arg' = replaceLoop env arg |> requireDimensionless "func"
            Units(FunctionN(Func, [name; arg']), 1Q)
        | FunctionN(Func, [name; param; body]) ->
            let boundVars = match param with Tupled ps -> ps | p -> [p]
            let bodyEnv = boundVars |> List.fold removeBound env
            let body' = replaceLoop bodyEnv body |> requireDimensionless "func"
            Units(FunctionN(Func, [name; param; body']), 1Q)
        | FunctionN(Log, [b; a]) ->
            let b' = replaceLoop env b |> requireDimensionless "log"
            let a' = replaceLoop env a |> requireDimensionless "log"
            Units(Expression.Log(b', a'), 1Q)
        | FunctionN(fn, args) ->
            let fnName = (string fn).ToLowerInvariant()
            let qs = args |> List.map (replaceLoop env >> requireDimensionless fnName)
            Units(FunctionN(fn, qs), 1Q)
        | Id(x, tag) ->
            let x' = replaceLoop env x
            Units.Create(Id(x'.Quantity, tag), x'.Unit, x'.DisplayBasis)
        | Generic(x, ty) ->
            let x' = replaceLoop env x
            Units.Create(Generic(x'.Quantity, ty), x'.Unit, x'.DisplayBasis)
        | Interval(a, b) ->
            let a' = replaceLoop env a
            let b' = replaceLoop env b
            if a'.Unit <> b'.Unit then failwith $"Units don't match {a'.UnitLabel}, {b'.UnitLabel}"
            Units.Create(Interval(a'.Quantity, b'.Quantity), a'.Unit, a'.DisplayBasis)
        | Tupled l ->
            let qs = l |> List.map (replaceLoop env >> requireDimensionless "tuple")
            Units(Tupled qs, 1Q)
        | Definition(a, b, s) ->
            let a' = replaceLoop env a |> requireDimensionless "definition"
            let b' = replaceLoop env b |> requireDimensionless "definition"
            Units(Definition(a', b', s), 1Q)

    let result = replaceLoop env e
    match result.Quantity with
    | Id _ -> result
    | _ -> Units.Create(Expression.simplifyLite result.Quantity, result.Unit, result.DisplayBasis)

let tryreplace vars e = 
    let u = replace vars e
    maybe {
        let! _ = u.Quantity.ToFloat()
        return u
    } 

let map f (q:Units) =
    Units(f q.Quantity, q.Unit )

let toCelsius (u:Units) =
    if u.Unit = Vars.K then
        Some(u.Quantity - 273.15)
    else None

let inline celsiusToFahrenheit c =
    Expression.toFloat(c * 9Q/5Q + 32Q)

let fahrenheitToCelsius f =
    5Q/9Q * (f - 32Q) |> Expression.toFloat

let fromCelsius (x:float) =
    (x + 273.15) * K

let toSItring n (toUnits:Units) (u:Units) =
    let x = tounits toUnits u |> Expression.forceToFloat
    
    if x = 0. then "zero"
    elif x < 1_000_000. then 
        if n > 6 then string (log10bucket n x)
        else (log10bucket n x).ToString("N" + string n)
    else
        let p = floorf(log10f (absf x))
        let r = bucketRange 0 3. p
        sprintf "%g%s%s" (round n (x / 10. ** r)) (pow10ToSIPrefix (int r)) (toUnits.AltUnit)
          
module Physics =
    type Energy = Units 
    type Time = Units
    type Mass = Units
    type Length = Units
    type Velocity = Units
    type Acceleration = Units
    type Information = Units  

    let planck = Expression.fromFloat64 6.62607015e-34 * J * sec
    let hbar = planck / (2 * Constants.pi)
    let speed_of_light = 299_792_458 * meter / sec
    let G = Expression.fromFloat64 6.674e-11 * meter ** 3 * kg ** -1 * sec ** -2
     
    /// The stefan boltzman constant is a physical constant relating the temperature of a black body to the energy radiated per unit surface area per unit time. It is the Stefan-Boltzmann constant σ = 2π^5k^4/(15c^2h^3) = 5.670374419e-8 W m^-2 K^-4.
    let stefan_boltzman =
        Expression.fromFloat64 5.670374419e-8 * W * meter ** -2 * K ** -4
 
    /// The Boltzmann constant is a physical constant relating energy at the individual particle level with temperature. It is the gas constant R divided by the Avogadro constant and has the same units as entropy.   
    let boltzman_constant = Expression.fromFloat64 1.380649e-23 * J / K
 
    let lightyear = ly
    let lightsecond = speed_of_light * sec
    let earth_radius = 6371 * km
    let earth_mass = 5.972 * 10Q**24 * kg 
    let mass_of_sun = 1.989 * 10Q**30 * kg
    let solar_system_mass = 1.0014 * mass_of_sun

    /// The heliosphere is the region of space where the solar wind is present. It is a bubble of charged particles that surrounds the solar system. The sun heliosphere distance is the distance from the sun to the edge of the heliosphere.
    let sun_heliosphere_distance = 90 * au 

    /// The sun sedna distance is the distance from the sun to the furthest object in the solar system. Sedna is found in the Oort cloud, a cloud of icy objects that surrounds the solar system.
    let sun_sedna_max_distance = 937 * au

    ///2019EU5 is an extreme trans-Neptunian object. It has an orbit that acheives the furthest object in the solar system as of 2023.
    let sun_2019EU5_max_distance = 2395 * au
 
    let density_water = 1 * gram / cm**3
    
    let infoToThermoUnits (b: Units) = (b * boltzman_constant * ln 2Q)/bits

    ///A quantum system of energy E needs at least a time of h/4E to go from one state to an orthogonal state
    let margolusLevitinLimit (e:Energy) =
        if e.Unit <> J.Unit then failwith "Not an energy unit"
        else planck / (4 * e):Time

    /// <summary>
    /// The Bekenstein bound is an upper limit on the entropy S, or information I, that can be contained within a given finite region of space which has a finite amount of energy—or conversely, the maximum amount of information required to perfectly describe a given physical system down to the quantum level.
    /// </summary>
    /// <param name="radius"></param>
    /// <param name="energy"></param> 
    let bekensteinBound (radius:Length) (energy:Energy) =  
        if radius.Unit <> meter.Unit then failwith "radius is not a unit of distance"
        if energy.Unit <> J.Unit then failwith "E is not a unit of energy"

        (2 * Operators.pi * boltzman_constant * radius * energy) / (hbar * speed_of_light) : Information
     
    ///Bremermann's limit is a limit on the maximum rate of computation that can be achieved in a self-contained system in the material universe
    let bremermannsLimit (mass:Mass) = 
        if mass.Unit <> kg.Unit then failwith "Must be a unit of mass" 
        bits * speed_of_light ** 2Q / planck * mass 

    let massToEnergy (m:Mass) = m * speed_of_light ** 2 : Energy 

    let energyToMass (e:Energy) = e / speed_of_light ** 2 : Mass

    let thermoToInfoUnits (t: Units) = t * (bits/(boltzman_constant * ln 2Q))

//a simple type system for setting up solveable equations with units

type UnitsExpr =
    | Val of Units
    | Const of Expression
    | Add of UnitsExpr * UnitsExpr 
    | Mul of UnitsExpr * UnitsExpr
    | Div of UnitsExpr * UnitsExpr
    | Pow of UnitsExpr * UnitsExpr
    | Neg of UnitsExpr
    | ForcedUnit of (UnitsExpr * Units)
    | Var of string

    //add
    static member (+) (a:UnitsExpr, b:UnitsExpr) = Add(a,b)
    static member (-) (a:UnitsExpr, b:UnitsExpr) = Add(a,Neg b)
    static member (*) (a:UnitsExpr, b:UnitsExpr) = Mul(a,b)
    static member (/) (a:UnitsExpr, b:UnitsExpr) = Mul(a, Pow(b, Const(-1Q)))
    static member ( ** ) (a:UnitsExpr, b:UnitsExpr) = Pow(a,b)
    static member ( ** ) (a:UnitsExpr, b:Expression) = Pow(a,Const b) 
    static member (~-) (a:UnitsExpr) = Neg a

module UnitsExpr =

    module Vars =
        let a = Var "a"
        let b = Var "b"
        let c = Var "c"
        //...
        let x = Var "x"
        let y = Var "y"
        let z = Var "z"
    let rec eval (env:seq<string*Units>) (e:UnitsExpr) =
        let env = dict env
        let rec eval e =
            match e with
            | Val u -> u
            | Const x -> Units(x, 1Q)
            | ForcedUnit _ -> failwith "Forced unit not allowed in eval"
            | Var v when env.ContainsKey v -> env[v]
            | Var x -> failwithf "Variable %s not found" x
            | Add(a,b) -> eval a + eval b
            | Mul(a,b) -> eval a * eval b
            | Div(a,b) -> eval a / eval b
            | Pow(a,Const b) -> Units.Pow(eval a, b)
            | Pow(a,b) -> 
                let b' = eval b
                if b'.Unit = 1Q then
                    Units.Pow(eval a, b'.Quantity)
                else failwith "Exponent must be a number"
            | Neg a -> - eval a
        eval e

    let rec containsVar (focusVar:UnitsExpr) (e:UnitsExpr) =
        match e with
        | Val _ -> false
        | Const _ -> false
        | ForcedUnit (a, _) -> containsVar focusVar a
        | Var _ as v -> v = focusVar
        | Add(a, b) -> containsVar focusVar a || containsVar focusVar b
        | Mul(a, b) -> containsVar focusVar a || containsVar focusVar b
        | Div(a, b) -> containsVar focusVar a || containsVar focusVar b
        | Pow(a, b) -> containsVar focusVar a || containsVar focusVar b
        | Neg a -> containsVar focusVar a

    let rec product = function
    | [] -> Val(Units(1Q, 1Q))
    | [x] -> x
    | x :: xs -> Mul(x, product xs)

    let rec divs = function
    | [] -> Val(Units(1Q, 1Q))
    | [x] -> x
    | x :: xs -> Div(x, divs xs)

    let rec sum = function
    | [] -> Val(Units(0Q, 1Q))
    | [x] -> x
    | x :: xs -> Add(x, sum xs)

 

        
