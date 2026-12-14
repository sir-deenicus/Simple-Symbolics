module SimpleSymbolics.MathLang.Parser

open System
open Prelude.Common 
open MathNet.Symbolics.Core
open MathNet.Symbolics 
open MathNet.Symbolics.Utils
open FParsec
open MathNet.Symbolics.NumberProperties
open System.Collections.Generic
open System.Globalization
open System.Net.Http
open System.Text.Json
open SimpleSymbolics.MathLang.Types
    
/// <summary>
/// Synchronously fetches the latest exchange rates from USD and returns them
/// as a Dictionary. This function blocks until the network request completes.
/// </summary>
let getUsdExchangeRates () : Dictionary<string, float> =
    let url = "https://open.er-api.com/v6/latest/USD"
    try
        eprintfn "Downloading exchange rates. Please wait..."
        use client = new HttpClient()
        client.Timeout <- TimeSpan.FromSeconds(3.0) // Set timeout here
        let jsonString = client.GetStringAsync(url).Result
        use jsonDoc = JsonDocument.Parse(jsonString)
        let ratesProperty = jsonDoc.RootElement.GetProperty("rates")
        match ratesProperty.Deserialize<Dictionary<string, float>>() with
        | null -> Dictionary<string, float>()
        | rates -> rates
    with
    | ex ->
        eprintfn "An error occurred: %s" ex.Message
        new Dictionary<string, float>()

let addCustomUnit key : Parser<unit, ParseState> =
    updateUserState (fun st -> { st with CustomUnits = Set.add key st.CustomUnits })

let usdExchangeRates = getUsdExchangeRates () 
 
let currencyDefinition (rates: Dictionary<string, float>) (target: string) =
    let code = target.ToUpperInvariant()
    let unavailable = 1Q, UnavailableCurrency code
    match rates.TryGetValue code with
    | true, value ->
        let rate =
            try Some (decimal value)
            with :? OverflowException -> None
        match rate with
        | Some rate when rate > 0M -> 1Q / Expression.fromDecimal rate, USD
        | _ -> unavailable
    | _ -> unavailable


// Each SI prefix has a word and a symbol spelling. A word joins only unit words and a symbol joins
// only unit symbols, so no prefixed form reads as another word (milliV, exam and petal never exist).
let siPrefixes =
    [ "giga", "G", Units.billion
      "mega", "M", Units.million
      "kilo", "k", 1000Q
      "centi", "c", 1 / 100Q
      "milli", "m", 1 / 1000Q
      "micro", "u", 1Q / Units.million
      "nano", "n", 1Q / Units.billion
      "pico", "p", 1Q / Units.trillion
      "tera", "T", Units.trillion
      "peta", "P", Units.quadrillion
      "exa", "E", Units.quintillion ]

let unitStrings =
    [ "gram", G
      "grams", G
      "meter", M
      "meters", M
      "second", S
      "seconds", S
      "watt", W
      "liters", L
      "liter", L
      "kelvin", K
      "ampere", A
      "amp", A
      "pound", LB
      "sec", S
      "bits", Bits
      "bit", Bits
      "flop", Flop
      "op", Flop
      "ops", Flop
      "joules", J
      "usd", USD
      "lb", LB
      "ft", Ft
      "J", J
      "W", W
      "g", G
      "m", M
      "s", S
      "L", L
      "N", N
      "K", K
      "A", A
      "l", L ]

let unitStringsLookUp =
    unitStrings
    |> List.rev
    |> List.map (swap >> Pair.applyToLeft UnitExpr.BasicUnit)
    |> dict
    |> Dict

let basicScaledUnit =
    [ "bytes", (8Q, Bits)
      "byte", (8Q, Bits)
      "B", (8Q, Bits)
      "oz", (Units.oz.Quantity / Units.lb.Quantity, LB)
      "in", (1 / 12Q, Ft)
      "inches", (1 / 12Q, Ft)
      "minute", (60Q, S)
      "minutes", (60Q, S)
      "hr", (3600Q, S)
      "hour", (3600Q, S)
      "day", (3600Q * 24, S)
      "week", (3600Q * 24 * 7, S)
      "month", (Units.month.Quantity, S)
      "year", (Units.year.Quantity, S)
      "yr", (Units.year.Quantity, S)
      "ngn", currencyDefinition usdExchangeRates "NGN"
      "gbp", currencyDefinition usdExchangeRates "GBP"
      "eur", currencyDefinition usdExchangeRates "EUR"
      "cny", currencyDefinition usdExchangeRates "CNY"
      "jpy", currencyDefinition usdExchangeRates "JPY" ]

// Names may denote compounds as well as scales of a basic dimension.
let namedUnits =
    let scale (value: Units.Units) (basis: Units.Units) unit =
        UnitExpr.Scale(value.Quantity / basis.Quantity, UnitExpr.BasicUnit unit)
    let coulombExpr = UnitExpr.Multiply(UnitExpr.BasicUnit A, UnitExpr.BasicUnit S)
    let voltExpr = UnitExpr.Divide(UnitExpr.BasicUnit J, coulombExpr)
    [ "mile", scale Units.mile Units.meter M
      "yard", scale Units.yard Units.meter M
      "au", scale Units.au Units.meter M
      "parsec", scale Units.parsec Units.meter M
      "ly", scale Units.ly Units.meter M
      "calorie", scale Units.calorie Units.J J
      "kcal", scale Units.food_calorie Units.J J
      "btu", scale Units.btu Units.J J
      "eV", scale Units.eV Units.J J
      "Wh", UnitExpr.Multiply(UnitExpr.BasicUnit W, scale Units.hr Units.sec S)
      "kgoe", scale Units.kgoe Units.J J
      "mtoe", scale Units.mtoe Units.J J
      "bp", scale Units.bp Units.bits Bits
      "flops", UnitExpr.Divide(UnitExpr.BasicUnit Flop, UnitExpr.BasicUnit S)
      "ounce", scale Units.oz Units.lb LB
      "tonne", scale Units.ton Units.gram G
      "tonnes", scale Units.ton Units.gram G
      "gallon", scale Units.gallon Units.liter L
      "cup", scale Units.cups Units.liter L
      "floz", scale Units.floz Units.liter L
      "tsp", scale Units.tsp Units.liter L
      "teaspoon", scale Units.tsp Units.liter L
      "tbsp", scale Units.tbsp Units.liter L
      "tablespoon", scale Units.tbsp Units.liter L
      "min", scale Units.minute Units.sec S
      "h", scale Units.hr Units.sec S
      "V", voltExpr
      "volt", voltExpr
      "coulomb", coulombExpr
      "picometre", UnitExpr.Scale(1Q / Units.trillion, UnitExpr.BasicUnit M)
      "picometres", UnitExpr.Scale(1Q / Units.trillion, UnitExpr.BasicUnit M) ]

let private binaryPrefixes =
    [ for word, symbol, exponent in ["kibi", "Ki", 1; "mebi", "Mi", 2; "gibi", "Gi", 3;
                                      "tebi", "Ti", 4; "pebi", "Pi", 5; "exbi", "Ei", 6] ->
          word, symbol, 1024Q ** exponent ]

let informationPrefixes =
    [ for word, symbol, scale in binaryPrefixes do
          yield word, scale
          yield symbol, scale ]

// SI prefixes attach to these names only. Imperial and customary names, and the minute, hour, day, week and
// month, take none, because a prefixed form could spell another word, as p + in = pin.
let private siSymbolNames =
    set [ "m"; "g"; "s"; "sec"; "L"; "l"; "N"; "J"; "W"; "Wh"; "A"; "K"; "V"; "B"; "eV"; "bp"; "yr"
          "usd"; "eur"; "gbp"; "cny"; "jpy"; "ngn" ]

let private siWordNames =
    set [ "meter"; "meters"; "gram"; "grams"; "second"; "seconds"; "liter"; "liters"; "watt"; "joules"
          "ampere"; "amp"; "kelvin"; "volt"; "coulomb"; "tonne"; "tonnes"; "calorie"; "parsec"; "year"
          "bit"; "bits"; "byte"; "bytes"; "flop"; "flops"; "op"; "ops" ]

// The prefixes T, P and E spell other words when joined to most symbols (TV, EV, PC), so they join only these.
let private largeSymbolNames = set [ "g"; "m"; "s"; "J"; "W"; "Wh"; "B"; "bp"; "eV"; "yr" ]

let private exactUnits =
    [ yield! unitStrings |> List.map (fun (s, u) -> s, UnitExpr.BasicUnit u)
      yield! basicScaledUnit |> List.map (fun (s, (e, u)) -> s, UnitExpr.Scale(e, UnitExpr.BasicUnit u))
      yield! namedUnits ]

// A built-in name is declared, or generated by joining a prefix's word or symbol spelling to a declared name.
// A binary prefix's column decides the origin even in mixed spellings: Ki + byte is a symbol join.
type private UnitOrigin =
    | Declared
    | WordPrefix
    | SymbolPrefix

// Each name keeps the origin and unit of its first declaration.
let private builtinUnits =
    let symbolPrefixes = siPrefixes |> List.map (fun (_, symbol, scale) -> SymbolPrefix, symbol, scale)
    let smallSymbolPrefixes = symbolPrefixes |> List.filter (fun (_, symbol, _) -> not (List.contains symbol ["T"; "P"; "E"]))
    let wordPrefixes = siPrefixes |> List.map (fun (word, _, scale) -> WordPrefix, word, scale)
    let binarySpellings =
        [ for word, symbol, scale in binaryPrefixes do
              yield WordPrefix, word, scale
              yield SymbolPrefix, symbol, scale ]
    // Base pairs use the Bits dimension but do not take binary information prefixes.
    let information = exactUnits |> List.filter (fun (name, _) -> List.contains name ["bit"; "bits"; "byte"; "bytes"; "B"])
    let join (s, u) (origin, prefix, num) = prefix + s, (origin, UnitExpr.Scale(num, u).Simplify())
    [ for (s, u) in exactUnits -> s, (Declared, u)
      for (s, _) as unit in exactUnits do
          let prefixes =
              if largeSymbolNames.Contains s then symbolPrefixes
              elif siSymbolNames.Contains s then smallSymbolPrefixes
              elif siWordNames.Contains s then wordPrefixes
              else []
          yield! prefixes |> List.map (join unit)
      for unit in information do
          yield! binarySpellings |> List.map (join unit) ]
    |> List.distinctBy fst

let allUnits = builtinUnits |> List.map (fun (name, (_, unit)) -> name, unit)

let knownUnits = Dict.ofSeq allUnits

let private builtinUnitOrigins = Dict.ofSeq builtinUnits

type private Probe =
    | Literal
    | Singular
    | Plural

// The resolver tries the literal name. Only after a miss does it build Humanizer's distinct singular and
// plural candidates.
// At each probe a declared built-in beats a custom unit, which beats a generated built-in.
// A one-letter built-in matches only the literal name. A plural probe never matches a symbol-prefixed
// name, so c never reaches cs, while a declared custom ks remains reachable from k.
// Inflected forms are candidates for existing units, never keys for new units.
let private resolveUnitName (customUnits: Set<string>) (name: string) =
    let tryExisting probe (candidate: string) =
        let builtin =
            match builtinUnitOrigins.TryGetValue candidate with
            | true, entry when probe = Literal || candidate.Length > 1 -> Some entry
            | _ -> None
        match builtin with
        | Some (Declared, unit) -> Some unit
        | _ when Set.contains candidate customUnits -> Some (UnitExpr.BasicUnit(Custom candidate))
        | Some (SymbolPrefix, _) when probe = Plural -> None
        | Some (_, unit) -> Some unit
        | None -> None

    // A candidate equal to an earlier spelling is dropped, so the earlier probe's eligibility applies.
    match tryExisting Literal name with
    | Some _ as unit -> unit
    | None ->
        let singular = Humanizer.InflectorExtensions.Singularize(name, inputIsKnownToBePlural = false)
        let plural = Humanizer.InflectorExtensions.Pluralize(name, inputIsKnownToBeSingular = false)
        [ if singular <> name then Singular, singular
          if plural <> name && plural <> singular then Plural, plural ]
        |> List.tryPick (fun (probe, candidate) -> tryExisting probe candidate)
  
let private isHorizontalSpace c = c = ' ' || c = '\t'

let ws = manySatisfy isHorizontalSpace

let ws1 : Parser<string, ParseState> = many1Satisfy isHorizontalSpace

let str_ws s = pstring s >>. ws

let private withCommaSeparator separates (parser: Parser<'a, ParseState>) =
    let set value = updateUserState (fun state -> { state with CommaSeparatesArguments = value })
    getUserState >>= fun state ->
        if state.CommaSeparatesArguments = separates then parser
        else set separates >>. parser .>> set state.CommaSeparatesArguments

let private isIdentifierChar c = isLetter c || isDigit c || c = '_'

let private keyword word =
    attempt (skipString word .>> notFollowedBy (satisfy isIdentifierChar))

let private unreserved : Parser<unit, ParseState> =
    notFollowedByL (choice (List.map keyword ["now"; "today"; "tomorrow"; "mod"])) "reserved word"

let private unitName =
    unreserved >>. many1SatisfyL isLetter "unit name"
 
let defineUnitParser =
    pstring "defunit:" >>. ws >>. unitName
    >>= fun key -> addCustomUnit key >>% DefineUnit key
        
// Parser for simple non-basic units
let basicScaledUnitParser: Parser<UnitExpr, ParseState> =
    choice
        [ for (str, (multiplier, unit)) in basicScaledUnit do
              let value = UnitExpr.Scale(multiplier, UnitExpr.BasicUnit unit)
              if str.Length = 1 then yield stringReturn str value
              else yield stringCIReturn str value ]

// Parser for basic units
let basicUnitParser: Parser<UnitExpr, ParseState> =
    choice
        [ for (str, unit) in unitStrings do
              if str.Length = 1 then
                  yield stringReturn str (UnitExpr.BasicUnit unit)
              else
                  yield stringCIReturn str (UnitExpr.BasicUnit unit) ]

// Forward reference for unitExpr parser
let unitExpr, unitExprRef = createParserForwardedToRef<UnitExpr, ParseState> ()

// Read a complete name before looking it up, so plural units retain their powers.
let knownUnitName =
    unitName
    >>= fun name ->
        getUserState >>= fun st ->
            match resolveUnitName st.CustomUnits name with
            | Some unit -> preturn unit
            | None -> fail "unknown unit"

// Powers bind to either a named unit or a parenthesized unit expression.
let unitAtom =
    attempt knownUnitName
    <|> attempt (
        (basicScaledUnitParser
         <|> basicUnitParser)
        .>> notFollowedBy (satisfy isLetter))
    <|> between (str_ws "(") (ws >>. str_ws ")") unitExpr

let unitPower =
    pipe2 unitAtom (opt (pstring "^" >>. pint32))
        (fun unitexpr exp ->
            match exp with
            | Some e -> UnitExpr.Power(unitexpr, e)
            | None -> unitexpr)

let unitTerm = unitPower

// Build the unitExpr parser. Spaces are allowed around * and /, but an operator only joins the
// unit when a unit follows it: in `(1 + 2) m / 2` the `/ 2` is left for arithmetic.
do
    let multiply = str_ws "*" >>% fun x y -> UnitExpr.Multiply(x, y)
    let divide = str_ws "/" >>% fun x y -> UnitExpr.Divide(x, y)
    unitExprRef.Value <-
        pipe2 unitTerm (many (attempt (ws >>. (multiply <|> divide) .>>. unitTerm)))
            (fun first rest -> List.fold (fun acc (op, u) -> op acc u) first rest)

let expr, exprRef = createParserForwardedToRef ()

let private numberSign : Parser<char option, ParseState> = opt (anyOf "+-")

let private integerDigits : Parser<string, ParseState> =
    many1Satisfy isDigit
    .>>. many (pchar '_' >>. many1Satisfy isDigit)
    |>> fun (first, rest) -> first + String.concat "" rest

let private wholeNumberText =
    pipe2 numberSign integerDigits (fun sign digits ->
        (sign |> Option.map string |> Option.defaultValue "") + digits)

let simpleNumber: Parser<_, ParseState> =
    let fractionalPartParser =
        opt (pchar '.' >>. manySatisfy isDigit |>> fun digits -> "." + digits)
    let exponentPartParser =
        opt (
            (pchar 'e' <|> pchar 'E')
            >>. pipe2 (opt (pchar '+' <|> pchar '-')) (many1Satisfy isDigit)
                    (fun signOpt digits ->
                        let signStr = signOpt |> Option.map string |> Option.defaultValue ""
                        "e" + signStr + digits))
    let buildFloat (numberStr: string) =
        Number(Utils.ofFloat (Double.Parse(numberStr, CultureInfo.InvariantCulture)))
    let integerNumber =
        pipe3 wholeNumberText fractionalPartParser exponentPartParser (fun whole fracOpt expOpt ->
            if fracOpt.IsNone && expOpt.IsNone then
                Number(Expression.FromInteger(BigInteger.Parse(whole)))
            else
                buildFloat (whole + defaultArg fracOpt "" + defaultArg expOpt ""))
    let fractionalOnly =
        pipe3 numberSign (pchar '.' >>. many1Satisfy isDigit) exponentPartParser (fun signOpt fracDigits expOpt ->
            let signStr = signOpt |> Option.map string |> Option.defaultValue ""
            let expStr = defaultArg expOpt ""
            let numberStr = signStr + "0." + fracDigits + expStr
            buildFloat numberStr)
    attempt fractionalOnly <|> integerNumber

let private clockTime : Parser<TimeOnly, ParseState> =
    let meridiem =
        let suffix = choice (List.map pstring ["am"; "pm"; "AM"; "PM"])
        suffix .>> notFollowedBy (satisfy isIdentifierChar) >>= fun name ->
            getUserState >>= fun state ->
                if state.CustomUnits.Contains name then fail "declared unit"
                else preturn (name = "pm" || name = "PM")

    let twoDigits = manyMinMaxSatisfy 2 2 isDigit
    let colonFields =
        let fields =
            pipe3 (manyMinMaxSatisfy 1 2 isDigit .>> pchar ':') twoDigits
                (opt (attempt (pchar ':' >>. twoDigits)))
                (fun hour minute second -> bigint (int hour), int minute, int (defaultArg second "0"))
        let wholeTime = notFollowedBy (satisfy (fun c -> isDigit c || c = '.'))
        pipe2 (attempt (fields .>> wholeTime)) (opt (attempt (ws >>. meridiem)))
            (fun (hour, minute, second) period -> hour, minute, second, period)

    let suffixedHour =
        attempt (integerDigits .>> ws .>>. meridiem)
        |>> fun (hour, period) -> BigInteger.Parse(hour), 0, 0, Some period

    (colonFields <|> suffixedHour) >>= fun (hour, minute, second, period) ->
        let minHour, maxHour = if period.IsSome then 1I, 12I else 0I, 23I
        if hour < minHour || hour > maxHour || minute > 59 || second > 59 then
            fail "invalid time"
        else
            let hour = int hour
            let hourOfDay =
                match period with
                | Some pm -> hour % 12 + (if pm then 12 else 0)
                | None -> hour
            preturn (TimeOnly(hourOfDay, minute, second))

let private temporal : Parser<Expr, ParseState> =
    let dateBoundary = notFollowedBy (satisfy (fun c -> isIdentifierChar c || c = '.'))
    let twoDigits = skipManyMinMaxSatisfy 2 2 isDigit
    let isoDate =
        let dateText =
            skipManyMinMaxSatisfy 4 4 isDigit >>. pchar '-' >>. twoDigits
            >>. pchar '-' >>. twoDigits .>> dateBoundary
        attempt (skipped dateText) >>= fun text ->
            match DateOnly.TryParseExact(text, "yyyy-MM-dd", CultureInfo.InvariantCulture, DateTimeStyles.None) with
            | true, date -> preturn (TemporalDate.Date date)
            | false, _ -> fail (sprintf "invalid date %s" text)

    let monthDay =
        let names =
            [ "january"; "february"; "march"; "april"; "may"; "june"
              "july"; "august"; "september"; "october"; "november"; "december" ]
        let monthName =
            names
            |> List.mapi (fun i name -> (skipStringCI name <|> skipStringCI (name.Substring(0, 3))) >>% (i + 1))
            |> choice
        let day = manyMinMaxSatisfy 1 2 isDigit .>> dateBoundary .>> notFollowedBy (pchar ':')
        attempt (monthName .>> ws1 .>>. day) >>= fun (month, day) ->
            let day = int day
            if day < 1 || day > DateTime.DaysInMonth(2000, month) then
                fail "invalid date"
            else
                preturn (TemporalDate.MonthDay(month, day))

    let date =
        choice
            [ isoDate
              monthDay
              keyword "today" >>% TemporalDate.Today
              keyword "tomorrow" >>% TemporalDate.Tomorrow ]
    let optionalTime =
        getUserState >>= fun state ->
            let separator =
                if state.CommaSeparatesArguments then ws1
                else str_ws "," <|> ws1
            opt (separator >>? clockTime)
    let dateOrDateTime =
        pipe2 date optionalTime (fun date time ->
            match time with
            | Some time -> TemporalLiteral.DateTime(date, time)
            | None -> TemporalLiteral.Date date)

    choice
        [ dateOrDateTime
          clockTime |>> TemporalLiteral.Time
          keyword "now" >>% TemporalLiteral.Now ]
    |>> Temporal

let scaleFactors =
    [ "million", 1_000_000Q
      "billion", 1_000_000_000Q
      "trillion", 1_000_000_000_000Q
      "quadrillion", 1_000_000_000_000_000Q
      "quintillion", Units.quintillion
      "sextillion", Units.sextillion
      "septillion", Units.septillion
      "octillion", Units.octillion
      "nonillion", Units.nonillion
      "decillion", Units.decillion ]

// `attempt` gives the space back when no scale word follows, so `5 m` leaves ` m` for a unit.
let scaledNumber: Parser<_, ParseState> =
    let choices = List.map (fun (str, factor) -> stringCIReturn str factor) scaleFactors

    let scaleWord =
        choice choices .>> opt (anyOf "sS") .>> notFollowedBy (satisfy isLetter)

    pipe2 simpleNumber (opt (attempt (ws >>. scaleWord))) (fun num scaleOpt ->
        match num, scaleOpt with
        | Number n, Some scale -> Number(n * scale)
        | _ -> num)

// A number and the unit expression after it: `1000 m^3` is 1000 * (m^3). The unit stops before
// arithmetic, so `5 m^3 * 3 kg` is two quantities. Unit names include plural forms.
let numberWithUnit =
    let withSpelling parser = withSkippedString (fun text value -> text, value) parser
    let isIntegerSpelling = String.forall (fun c -> isDigit c || c = '_' || c = '+' || c = '-')
    pipe2 (withSpelling scaledNumber .>> ws) (withSpelling unitExpr .>> notFollowedBy (satisfy isLetter))
        (fun (numberText, number) (unitText, unit) ->
            match number, unit, unitText.ToLowerInvariant() with
            | Number(Expression.Number n as coefficient), UnitExpr.Scale(_, UnitExpr.BasicUnit S), ("month" | "months")
                when isIntegerSpelling numberText -> CalendarMonths(n.Numerator, coefficient, unit)
            | Number(Expression.Number n as coefficient), UnitExpr.Scale(_, UnitExpr.BasicUnit S), ("year" | "years" | "yr" | "yrs")
                when isIntegerSpelling numberText -> CalendarMonths(n.Numerator * 12I, coefficient, unit)
            | _ -> UnitExpr(number, unit))

let identifierString: Parser<string, ParseState> =
    unreserved >>. many1Satisfy2L isLetter isIdentifierChar "identifier"

let variableParser: Parser<Expr, ParseState> =
    identifierString
    |>> (Expression.Symbol >> Variable)

// A variable, optionally followed by a unit: `a kg`.
let variableWithUnit : Parser<Expr, ParseState> =
    variableParser >>= fun var ->
        (attempt (ws1 >>. unitExpr |>> fun u -> UnitExpr(var, u))) <|> preturn var

let numberWithCustomUnit: Parser<_, ParseState> =
    pipe2
        (scaledNumber .>> ws) // Parse a floating-point number followed by optional spaces
        unitName
        (fun num name -> num, name)
    >>= fun (num, name) ->
        getUserState >>= fun st ->
            match resolveUnitName st.CustomUnits name with
            | Some unit -> preturn (UnitExpr(num, unit))
            | None -> addCustomUnit name >>% UnitExpr(num, UnitExpr.BasicUnit(Custom name))

let private unary (f: Expression -> Expression) =
    { MinArgs = 1; MaxArgs = 1; Apply = List.exactlyOne >> f }

let private roundBuiltin =
    function
    | [ e ] -> Rational.round e
    | [ e; Expression.Number n ] when n.IsInteger -> Rational.round(e, int n.Numerator)
    | _ -> failwith "round: the precision must be an integer, as in round(x, 3)"

let private factorPolynomial x p =
    Solving.Polynomial.factor x p |> fst |> Option.defaultValue p

// Integers get prime factors; univariate polynomials get rational linear factors.
// Several variables get the common factor of every term after expansion.
let private factorBuiltin =
    function
    | [ Expression.Number n as e ] when n.IsInteger ->
        match primeFactorsExpr e with
        | Some p when n.Numerator.Sign < 0 -> -p
        | Some p -> p
        | None -> e
    | [ p ] ->
        let p = Algebraic.expand p
        match Seq.toList (Polynomial.variables p) with
        | [ x ] -> factorPolynomial x p
        | [] -> p
        | _ ->
            match Algebraic.commonFactor p with
            | Some (k, c) -> k * c
            | None -> failwith "factor: no factor is common to every term; name one variable, as in factor(p, x)"
    | [ p; x ] -> factorPolynomial x (Algebraic.expand p)
    | _ -> failwith "factor expects 1 or 2 arguments"

let builtins =
    Dictionary<string, Builtin>(
        dict
            [ "cos", unary Expression.Cos
              "sin", unary Expression.Sin
              "tan", unary Expression.Tan
              "ln", unary Expression.Ln
              "exp", unary Expression.Exp
              "sqrt", unary Expression.Sqrt
              "eval", unary Differentiation.Dx
              "expand", unary Algebraic.expand
              "floor", unary floor
              "ceil", unary ceil
              "round", { MinArgs = 1; MaxArgs = 2; Apply = roundBuiltin }
              // integers only; Undefined otherwise
              "gcd", { MinArgs = 2; MaxArgs = Int32.MaxValue; Apply = Numbers.gcd }
              "lcm", { MinArgs = 2; MaxArgs = Int32.MaxValue; Apply = Numbers.lcm }
              "factor", { MinArgs = 1; MaxArgs = 2; Apply = factorBuiltin } ],
        StringComparer.OrdinalIgnoreCase)

let isBuiltin name =
    builtins.ContainsKey name
    || String.Equals(name, "D", StringComparison.OrdinalIgnoreCase)
    || String.Equals(name, "simplify", StringComparison.OrdinalIgnoreCase)

let validateBuiltinArity name n =
    let b = builtins[name]

    if n < b.MinArgs || n > b.MaxArgs then
        let expected =
            if b.MinArgs = b.MaxArgs then
                sprintf "%d argument%s" b.MinArgs (if b.MinArgs = 1 then "" else "s")
            elif b.MaxArgs = Int32.MaxValue then sprintf "at least %d arguments" b.MinArgs
            else sprintf "%d to %d arguments" b.MinArgs b.MaxArgs
        failwithf "%s expects %s, got %d" name expected n

let applyBuiltin name (args: Expression list) =
    validateBuiltinArity name (List.length args)
    builtins[name].Apply args

// Every call, built-in or user-defined, is name(arg, ...). Arguments are full expressions.
let argList : Parser<Expr list, ParseState> =
    let args = sepBy1 (expr .>> ws) (str_ws ",")
    between (str_ws "(") (pstring ")") (withCommaSeparator true args)

// A mode is a complete keyword, independent of variable bindings and custom units.
let private simplifyMode : Parser<SimplificationLevel, ParseState> =
    identifierString >>= fun mode ->
        match mode.ToLowerInvariant() with
        | "light" -> preturn SimplificationLevel.Low
        | "full" -> preturn SimplificationLevel.Mid
        | "fuller" -> preturn SimplificationLevel.High
        | _ -> fail "simplify mode must be light, full, or fuller"

let private simplifyArgs : Parser<Expr, ParseState> =
    let arity = "simplify expects 1 or 2 arguments: simplify(expression[, light|full|fuller])"
    let args =
        notFollowedByL (pchar ')') arity >>. expr .>> ws
        >>= fun body ->
            (pchar ')' >>% Simplify(SimplificationLevel.Default, body))
            <|> (str_ws "," >>. (simplifyMode <?> "simplify mode: light, full, or fuller") .>> ws
                 .>> (pchar ')' <?> arity) |>> fun level -> Simplify(level, body))
            <?> arity
    str_ws "(" >>. withCommaSeparator true args

let callParser : Parser<Expr, ParseState> =
    attempt (identifierString .>> ws .>> lookAhead (pchar '(')) >>= fun name ->
        if String.Equals(name, "simplify", StringComparison.OrdinalIgnoreCase) then simplifyArgs
        else
            argList >>= fun args ->
                if String.Equals(name, "D", StringComparison.OrdinalIgnoreCase) then
                    match args with
                    | [ body; (Variable(Identifier _) as variable) ] -> preturn (Differential(variable, body))
                    | _ -> fail "D expects an expression and a variable: D(expression, x)"
                else preturn (if isBuiltin name then FunctionCall(name, args) else UserFunctionCall(name, args))

// Leibniz notation takes the arithmetic expression to its right; parentheses delimit it.
let derivativeBody, derivativeBodyRef = createParserForwardedToRef<Expr, ParseState> ()
let differentialParser : Parser<Expr, ParseState> =
    pstring "d/d" >>. pipe2 (variableParser .>> ws) derivativeBody (fun variable body -> Differential(variable, body))

let solveForParser: Parser<Expr, ParseState> =
    let target = variableParser .>> ws .>> skipStringCI "in" .>> ws
    // Include "in" in the attempted prefix so "solve for real in ..." keeps its target.
    let realTarget =
        attempt (skipStringCI "real" >>. ws1 >>. target)
        |>> fun v -> Solving.ScalarDomain.Real, v
    let complexTarget = target |>> fun v -> Solving.ScalarDomain.Complex, v
    skipStringCI "solve"
    >>. ws1
    >>. skipStringCI "for"
    >>. ws1
    >>. pipe2 (realTarget <|> complexTarget) expr (fun (domain, v) e -> SolveFor(domain, v, e))

let solveForAltParser: Parser<Expr, ParseState> =
    skipStringCI "solveFor"
    >>. ws1
    >>. pipe2 variableParser (ws1 >>. expr) (fun v e -> SolveFor(Solving.ScalarDomain.Complex, v, e))

let logParser =
    pstring "log" >>. str_ws "_" >>. (variableParser <|> simpleNumber)
    .>> str_ws "("
    .>>. expr
    .>> str_ws ")"
    |>> fun (base_, arg) -> Log(base_, arg)

let parens : Parser<Expr, ParseState> =
    let openParen  = pstring "(" >>. ws
    let closeParen = ws >>. pstring ")"
    pipe2
        (between openParen closeParen (withCommaSeparator false expr))
        (opt (attempt (ws >>. unitExpr)))
        (fun expr unitexpr ->
            match unitexpr with
            | Some u -> UnitExpr(expr, u)
            | None -> expr)

// Replace the previous standaloneUnitAsOne with a unitExpr-based version
let standaloneUnitAsOne : Parser<Expr, ParseState> =
    // Try to interpret a bare unit expression as an implicit 1 * unit.
    // This supports composite units too (e.g., kg*m/s^2).
    unitExpr
    |>> fun u -> UnitExpr(Number (Expression.FromInteger 1I), u)

let private atomChoices : Parser<Expr, ParseState> =
    choice
        [ temporal .>> ws
          attempt logParser
          callParser .>> ws
          attempt (parens .>> ws)
          attempt (numberWithUnit .>> ws)
          attempt (numberWithCustomUnit .>> ws)
          attempt (standaloneUnitAsOne .>> ws)
          attempt (variableWithUnit .>> ws)
          attempt (scaledNumber .>> ws)
          simpleNumber .>> ws ]

let choices: Parser<Expr, ParseState> =
    choice
        [ attempt defineUnitParser
          attempt differentialParser
          attempt solveForParser
          attempt solveForAltParser
          atomChoices ]

let powchoices: Parser<Expr, ParseState> =
    choice
        [ temporal .>> ws
          attempt logParser
          attempt differentialParser
          callParser .>> ws
          attempt (parens .>> ws)
          attempt (variableParser .>> ws)
          attempt (scaledNumber .>> ws)
          simpleNumber .>> ws ]

let addOp: Parser<_, ParseState> = ws >>. str_ws "+" >>% Add
let subOp: Parser<_, ParseState> = ws >>. str_ws "-" >>% Subtract
let mulOp: Parser<_, ParseState> = ws >>. str_ws "*" >>% Multiply
let divOp: Parser<_, ParseState> = ws >>. str_ws "/" >>% Divide
let powOp: Parser<_, ParseState> = pstring "^" >>% Power

// A numeric coefficient binds less tightly than pi's exponent: 2 pi^2 = 2 * (pi^2).
let private numberTimesPi =
    pipe2 (scaledNumber .>> ws) (keyword "pi" .>> ws) (fun n _ -> n)
    >>= fun number ->
        getUserState >>= fun state ->
            if Set.contains "pi" state.CustomUnits then fail "pi is a custom unit"
            else
                pipe2 (opt (powOp >>. powchoices)) (opt (attempt unitExpr)) (fun exponent unit ->
                    let pi = Variable(Expression.Symbol "pi")
                    let value = match exponent with Some e -> Power(pi, e) | None -> pi
                    let value = match unit with Some u -> UnitExpr(value, u) | None -> value
                    Multiply(number, value)) .>> ws

let term =
    attempt numberTimesPi <|>
    pipe2 choices (opt (powOp >>. powchoices)) (fun baseexpr exp ->
        match exp with
        | Some e -> Power(baseexpr, e)
        | None -> baseexpr)

// Parser for unit output specification
let unitOutputParser = str_ws ":" >>. unitExpr
  
let compoundUnitParser : Parser<UnitExpr list, ParseState> =
    pipe2 
        (unitExpr .>> ws1)           // first unit followed by required whitespace
        (sepBy1 unitExpr ws1)        // one or more additional units
        (fun first rest -> first::rest)

// OUTPUT MODIFIER (unit | float | eng [n])
type OutputModifier =
    | UnitMod of UnitExpr
    | CompoundUnitMod of UnitExpr list 
    | FloatMod
    | EngMod of int option

let floatModifier = skipStringCI "float" >>% FloatMod

let engModifier =
    skipStringCI "eng"
    >>. opt (ws >>. pint32)
    |>> EngMod
 
let outputModifierParser : Parser<OutputModifier, ParseState> =
    str_ws ":" >>.
        (attempt floatModifier
         <|> attempt engModifier
         <|> attempt (compoundUnitParser |>> CompoundUnitMod)  // try compound first
         <|> (unitExpr |>> UnitMod))

let opApply op a b = op (a, b)

// Parse multiplication and division
let factor = chainl1 term (mulOp <|> divOp |>> opApply)

let private modPrefix : Parser<unit, ParseState> =
    // The left term already consumed its trailing whitespace.
    let afterSpace : Parser<unit, ParseState> =
        fun stream ->
            if isHorizontalSpace (stream.Peek(-1)) then preturn () stream
            else fail "expected whitespace before mod" stream
    let beforeTerm = followedBy (satisfy (fun c -> isHorizontalSpace c || c = '('))
    afterSpace >>. keyword "mod" .>> beforeTerm .>> skipManySatisfy isHorizontalSpace

// A whole line: a function definition or an expression.
let statement, statementRef = createParserForwardedToRef<Expr, ParseState> ()

// Parse addition and subtraction
do
    let arithmetic = chainl1 factor (addOp <|> subOp |>> opApply)
    derivativeBodyRef.Value <- arithmetic

    // A side can end with a remainder or a derivative evaluation request.
    let evaluatedArithmetic =
        arithmetic >>= fun body ->
            (modPrefix >>. atomChoices |>> fun modulus -> Modulo(body, modulus))
            <|> (pchar '?' .>> ws >>% FunctionCall("eval", [body]))
            <|> preturn body

    let equationParser =
        pipe2 evaluatedArithmetic (opt (ws >>. pchar '=' >>. ws >>. evaluatedArithmetic)) (fun left rightOpt ->
            match rightOpt with
            | Some right -> Equation(left, right)
            | None -> left)

    // f(x, y) = body. Built-in names can't be redefined, so `cos(x) = 1/2` stays an equation.
    let functionDefParser : Parser<Expr, ParseState> =
        let name =
            identifierString >>= fun n -> if isBuiltin n then fail "built-in function name" else preturn n
        let parameters = between (str_ws "(") (str_ws ")") (sepBy1 (identifierString .>> ws) (str_ws ","))
        let header = attempt ((name .>> ws) .>>. parameters .>> str_ws "=")
        pipe2 header evaluatedArithmetic (fun (name, ps) body ->
            DefineFunction(name, ps, body))

    // x <- body. Only at the start of a line, like a definition. `<` is not an operator yet;
    // if comparisons are added, `<-` stays assignment and `x < -3` needs the space.
    let assignParser : Parser<Expr, ParseState> =
        let header = attempt (identifierString .>> ws .>> str_ws "<-")
        pipe2 header evaluatedArithmetic (fun name body -> Assign(name, body))

    // Definitions are recognised only at the start of a line, so `f(x) = 3` inside an
    // expression (e.g. after `solve for x in`) is an equation.
    statementRef.Value <- assignParser <|> functionDefParser <|> expr

    exprRef.Value <-
        pipe2 equationParser (opt outputModifierParser) (fun e modifierOpt ->
            match modifierOpt with
            | None -> e
            | Some (UnitMod u) -> ForcedUnitOutput(e, u)
            | Some (CompoundUnitMod units) -> ForcedCompoundUnitOutput(e, units)
            | Some FloatMod -> FormatFloat e
            | Some (EngMod n) -> FormatToEnglish(e, n))
 
let private lineParser = ws >>. statement .>> ws .>> eof

/// Parses one line starting from `state`, returning the result and the state after it.
let parseLine (state: ParseState) (input: string) : Expr * ParseState =
    match runParserOnString lineParser state "" input with
    | Success(result, state', _) -> result, state'
    | Failure(errorMsg, _, _) -> failwith errorMsg

let parseStateOf (env: Env) =
    { CustomUnits = Set.ofSeq env.CurrentCustomUnits
      CommaSeparatesArguments = false }

/// Parses one line against what `env` has defined so far.
let parseIn (env: Env) (input: string) : Expr =
    if String.IsNullOrWhiteSpace (input.Trim()) then failwith "input is empty"
    else parseLine (parseStateOf env) input |> fst

/// Parses several lines in order, ignoring blank ones. A custom unit introduced on one line
/// is known to the lines after it, as it would be if the lines were parsed one at a time.
let mparseIn (env: Env) (input: string) : Expr list =
    if String.IsNullOrWhiteSpace input then
        []
    else
        input.Replace("\r\n", "\n").Split('\n')
        |> Array.map (fun l -> l.TrimEnd())
        |> Array.filter (fun l -> l.Trim() <> "")
        |> Array.mapFold
            (fun state line ->
                try parseLine state line
                with Microsoft.FSharp.Core.Operators.Failure msg -> failwithf "Line parse error: %s\nLine: %s" msg line)
            (parseStateOf env)
        |> fst
        |> Array.toList

/// Parses one line against what `env` has defined so far. A syntax error comes back as `Error`.
let parse (env: Env) (input: string) : Result<Expr, string> =
    if String.IsNullOrWhiteSpace (input.Trim()) then failwith "input is empty"
    else
        match runParserOnString lineParser (parseStateOf env) "" input with
        | Success(result, _, _) -> Result.Ok result
        | Failure(errorMsg, _, _) -> Result.Error errorMsg
