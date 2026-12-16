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

let private isLineSpace c = isHorizontalSpace c || c = '\n'

/// The whitespace test of the current state: a line break is space only inside a list.
let private spaceTest : Parser<char -> bool, ParseState> =
    getUserState |>> fun state -> if state.LineBreakIsSpace then isLineSpace else isHorizontalSpace

let ws : Parser<string, ParseState> = spaceTest >>= manySatisfy

let ws1 : Parser<string, ParseState> = spaceTest >>= many1Satisfy

let str_ws s = pstring s >>. ws

/// Runs parser with the flags that `set` gives, then restores the flags. Custom units that the
/// parser adds stay, because they extend the rest of the line.
let private withFlags (set: ParseState -> ParseState) (parser: Parser<'a, ParseState>) =
    getUserState >>= fun before ->
        let restore (after: ParseState) =
            { after with
                CommaSeparatesArguments = before.CommaSeparatesArguments
                LineBreakIsSpace = before.LineBreakIsSpace }
        updateUserState set >>. parser .>> updateUserState restore

let private withCommaSeparator separates parser =
    withFlags (fun state -> { state with CommaSeparatesArguments = separates }) parser

let private isIdentifierChar c = isLetter c || isDigit c || c = '_'

let private keyword word =
    attempt (skipString word .>> notFollowedBy (satisfy isIdentifierChar))

let private unreserved : Parser<unit, ParseState> =
    notFollowedByL (choice (List.map keyword ["now"; "today"; "tomorrow"; "mod"; "trace"; "open"; "undef"; "list"])) "reserved word"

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

let private binary (f: Expression -> Expression -> Expression) =
    { MinArgs = 2; MaxArgs = 2; Apply = function [ a; b ] -> f a b | args -> failwithf "expected 2 arguments, got %d" args.Length }

let private nary (fn: Function) =
    { MinArgs = 2; MaxArgs = Int32.MaxValue; Apply = fun args -> FunctionN(fn, args) }

let private rawFunction (fn: Function) = unary (fun x -> Function(fn, x))

let private factorialBuiltin =
    function
    | Expression.Number n when n.IsInteger && n.Numerator.Sign >= 0 -> NumberProperties.factorial n.Numerator |> Expression.FromInteger
    | Expression.Number _ | Approximation _ -> failwith "factorial needs a non-negative integer"
    | x -> Function(Fac, x)

let builtins =
    Dictionary<string, Builtin>(
        dict
            [ "cos", unary Expression.Cos
              "sin", unary Expression.Sin
              "tan", unary Expression.Tan
              "sec", unary Expression.Sec
              "csc", unary Expression.Csc
              "cot", unary Expression.Cot
              "asin", unary Expression.ArcSin
              "acos", unary Expression.ArcCos
              "atan", unary Expression.ArcTan
              "atan2", binary Operators.arctan2
              "asec", unary Expression.ArcSec
              "acsc", unary Expression.ArcCsc
              "acot", unary Expression.ArcCot
              "sinh", unary Expression.Sinh
              "cosh", unary Expression.Cosh
              "tanh", unary Expression.Tanh
              "sech", unary Expression.Sech
              "csch", unary Expression.Csch
              "coth", unary Expression.Coth
              "asinh", unary Expression.ArcSinh
              "acosh", unary Expression.ArcCosh
              "atanh", unary Expression.ArcTanh
              "acsch", unary Expression.ArcCsch
              "acoth", unary Expression.ArcCoth
              "ln", unary Expression.Ln
              "log10", unary Expression.Log
              "exp", unary Expression.Exp
              "sqrt", unary Expression.Sqrt
              "abs", unary Expression.Abs
              "factorial", unary factorialBuiltin
              "gamma", rawFunction Gamma
              "lngamma", unary (fun x -> Expression.Ln(Function(Gamma, x)))
              "erf", rawFunction Erf
              "eval", unary Differentiation.Dx
              "expand", unary Algebraic.expand
              "floor", unary floor
              "ceil", unary ceil
              "round", { MinArgs = 1; MaxArgs = 2; Apply = roundBuiltin }
              // integers only; Undefined otherwise
              "gcd", { MinArgs = 2; MaxArgs = Int32.MaxValue; Apply = Numbers.gcd }
              "lcm", { MinArgs = 2; MaxArgs = Int32.MaxValue; Apply = Numbers.lcm }
              "min", nary Min
              "max", nary Max
              "choose", binary (fun n k -> FunctionN(Choose, [ n; k ]))
              "factor", { MinArgs = 1; MaxArgs = 2; Apply = factorBuiltin } ],
        StringComparer.OrdinalIgnoreCase)

let isBuiltin (name: string) =
    builtins.ContainsKey name || namedBuiltinNames.Contains(name.ToLowerInvariant())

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

type private CallArg =
    | ArgExpr of Expr
    | Placeholder

let private placeholderError =
    "_ can only be a whole argument of a call, such as round(_, 2); write a lambda for anything else, such as e -> e + 1"

let private failPlaceholder : Parser<Expr, ParseState> =
    updateUserState id >>. fail placeholderError

let private misplacedPlaceholder : Parser<Expr, ParseState> =
    pchar '_' >>. failPlaceholder

let private placeholderArg : Parser<CallArg, ParseState> =
    (attempt (pchar '_' >>. ws >>. followedBy (anyOf ",)")) >>% Placeholder)
    <|> (expr |>> ArgExpr)

let private wrapPlaceholders parameters body =
    match parameters with
    | [] -> body
    | first :: rest -> Lambda((first, rest), body)

let private expandPlaceholders (args: CallArg list) =
    let step (nextIndex, parameters) =
        function
        | ArgExpr arg -> arg, (nextIndex, parameters)
        | Placeholder ->
            let name = sprintf "_%d" nextIndex
            let parameter = { SymbolName = name; SourceName = None }
            Variable(Expression.Symbol name), (nextIndex + 1, parameter :: parameters)
    let exprs, (_, revParameters) = List.mapFold step (1, []) args
    List.rev revParameters, exprs

// Every call, built-in or user-defined, is name(arg, ...). Arguments are full expressions or `_`.
let private argList : Parser<CallArg list, ParseState> =
    let args = sepBy1 (placeholderArg .>> ws) (str_ws ",")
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
        notFollowedByL (pchar ')') arity >>. placeholderArg .>> ws
        >>= fun first ->
            let parameters, exprs = expandPlaceholders [ first ]
            let body = List.exactlyOne exprs
            let make level = wrapPlaceholders parameters (Simplify(level, body))
            (pchar ')' >>% make SimplificationLevel.Default)
            <|> (str_ws "," >>. (simplifyMode <?> "simplify mode: light, full, or fuller") .>> ws
                 .>> (pchar ')' <?> arity) |>> make)
            <?> arity
    str_ws "(" >>. withCommaSeparator true args

/// D takes the differentiation variable first, as the library's `Differentiation.D dx e` does.
/// `D(x)` alone is an ordinary call with fewer arguments than D requires, which the evaluator
/// makes a partial.
let private differentiationCall name =
    function
    | [ Variable(Identifier _) as variable; body ] -> preturn (Differential(variable, body))
    | [ Variable(Identifier _) ] as args -> preturn (Call(Variable(Expression.Symbol name), args))
    | _ -> fail "D expects the differentiation variable first: D(x, expression)"

let private logBase : Parser<Expr, ParseState> =
    pstring "log" >>. str_ws "_" >>. (variableParser <|> simpleNumber) .>> str_ws "("

let callParser : Parser<Expr, ParseState> =
    let named target name = String.Equals(name, target, StringComparison.OrdinalIgnoreCase)
    let logPlaceholder = attempt (logBase >>. pchar '_' >>. ws >>. pchar ')') >>. failPlaceholder
    let namedCall =
        attempt (identifierString .>> ws .>> lookAhead (pchar '(')) >>= fun name ->
            if named "simplify" name then simplifyArgs
            else
                argList >>= fun args ->
                    let parameters, exprs = expandPlaceholders args
                    let built =
                        match exprs with
                        | _ when named "D" name -> differentiationCall name exprs
                        | [ operand ] when named "hold" name -> preturn (Hold operand)
                        | _ when named "hold" name -> fail "hold expects one expression: hold(expression)"
                        | _ when builtins.ContainsKey name -> preturn (FunctionCall(name, exprs))
                        | _ -> preturn (Call(Variable(Expression.Symbol name), exprs))
                    built |>> wrapPlaceholders parameters
    logPlaceholder <|> namedCall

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
    logBase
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

// The list and trace atoms reach the whole expression grammar, so they are set with it below.
let listAtom, listAtomRef = createParserForwardedToRef<Expr, ParseState> ()
let traceAtom, traceAtomRef = createParserForwardedToRef<Expr, ParseState> ()

let private atomChoices : Parser<Expr, ParseState> =
    choice
        [ temporal .>> ws
          traceAtom .>> ws
          listAtom .>> ws
          attempt logParser
          callParser .>> ws
          attempt (parens .>> ws)
          attempt (numberWithUnit .>> ws)
          attempt (numberWithCustomUnit .>> ws)
          attempt (variableWithUnit .>> ws)
          attempt (scaledNumber .>> ws)
          simpleNumber .>> ws
          misplacedPlaceholder ]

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
          simpleNumber .>> ws
          misplacedPlaceholder ]

let addOp: Parser<_, ParseState> = ws >>. str_ws "+" >>% Add
// `->` belongs to a lambda and is never a minus.
let subOp: Parser<_, ParseState> = attempt (ws >>. pchar '-' .>> notFollowedBy (pchar '>')) >>. ws >>% Subtract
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

/// The parameter of a section or of a written-number step. Identifiers start with a letter, so
/// no user name can be this name.
let stepParameter = "_1"

let private overStepParameter op operand =
    let parameter = { SymbolName = stepParameter; SourceName = None }
    Lambda((parameter, []), op (Variable(Expression.Symbol stepParameter), operand))

/// `*2`, `/2` and `^2`: an operator whose left operand is missing. The operand is what the
/// operator takes on its right in ordinary arithmetic.
let section : Parser<Expr, ParseState> =
    choice
        [ str_ws "*" >>. term |>> overStepParameter Multiply
          str_ws "/" >>. term |>> overStepParameter Divide
          pstring "^" >>. powchoices |>> overStepParameter Power ]

/// A pipe right side or list entry as a step function: a written number k adds k, and every
/// other step is unchanged.
let asStep =
    function
    | Number _ as k -> overStepParameter Add k
    | step -> step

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
    spaceTest >>= fun isSpace ->
        let afterSpace : Parser<unit, ParseState> =
            fun stream ->
                if isSpace (stream.Peek(-1)) then preturn () stream
                else fail "expected whitespace before mod" stream
        let beforeTerm = followedBy (satisfy (fun c -> isSpace c || c = '('))
        afterSpace >>. keyword "mod" .>> beforeTerm .>> skipManySatisfy isSpace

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

    // The text a parser read, without its surrounding whitespace, beside the parsed value.
    let written parser = withSkippedString (fun (text: string) value -> text.Trim(), value) parser

    // A pipeline as a lambda, or as a chain folded into calls. The parser is set below.
    let pipeline, pipelineRef = createParserForwardedToRef<Expr, ParseState> ()

    let parameterList =
        between (str_ws "(") (str_ws ")") (sepBy1 (identifierString .>> ws) (str_ws ","))

    // A lambda has one bare parameter or a parenthesized group. The arrow commits the header.
    let lambda =
        let single = identifierString .>> ws |>> fun name -> name, []
        let grouped =
            parameterList >>= function
            | first :: (_ :: _ as rest) -> preturn (first, rest)
            | _ -> fail "a grouped lambda needs at least two parameters"
        let header = attempt ((single <|> grouped) .>> str_ws "->")
        header >>= fun (first, rest) ->
            let names = first :: rest
            if Set.count (Set.ofList names) <> List.length names then
                fail "lambda parameters must be distinct"
            else
                let parameter name = { SymbolName = name; SourceName = Some name }
                pipeline |>> fun body -> Lambda((parameter first, List.map parameter rest), body)

    let rightSide =
        choice
            [ lambda
              section
              attempt (scaledNumber .>> ws)
              callParser .>> ws
              variableParser .>> ws
              parens .>> ws ]

    // A written chain: the start and the ordered right sides, each with its written text.
    let chain =
        let pipe = attempt (ws >>. skipString "|>") >>. ws
        written equationParser .>>. many (pipe >>. written rightSide)

    // `x |> f(y)` is `Call(Call(f, [y]), [x])`: each right side builds one outer call.
    let plainPipeline =
        chain |>> fun ((_, start), rightSides) ->
            List.fold (fun piped (_, step) -> Call(asStep step, [ piped ])) start rightSides

    pipelineRef.Value <- lambda <|> plainPipeline

    let stringLiteral =
        between (pchar '"') (pchar '"' <?> "closing quote") (manySatisfy (fun c -> c <> '"' && c <> '\n'))

    // `[a; b, "label"; "comment"]`. Inside the list a comma ends an entry and a line break is space.
    listAtomRef.Value <-
        let label = str_ws "," >>. stringLiteral .>> ws
        // A name that is the whole entry reads as a pipe right side reads it: a name, never a unit.
        let bareName = attempt (variableParser .>> ws .>> followedBy (anyOf ";,]"))
        let entry =
            (stringLiteral .>> ws |>> Text)
            <|> pipe2 (written (bareName <|> section <|> expr)) (opt label) (fun (text, step) label -> Item(text, step, label))
        let inList state = { state with CommaSeparatesArguments = true; LineBreakIsSpace = true }
        pchar '[' >>. withFlags inList (ws >>. sepBy (entry .>> ws) (str_ws ";") .>> pchar ']')
        |>> Expr.List

    // `trace (e |> f |> g)` is `trace e [f; g]`. A parenthesized pipeline directly after trace is
    // the whole trace, and any other start is read at the equation level before its list.
    traceAtomRef.Value <-
        let pipelineForm =
            let wholeChain =
                chain .>> ws >>= fun (start, rightSides) ->
                    if List.isEmpty rightSides then fail "a pipeline" else preturn (start, rightSides)
            attempt (str_ws "(" >>. withCommaSeparator false wholeChain .>> pchar ')')
            |>> fun ((startText, start), rightSides) ->
                let items = rightSides |> List.map (fun (text, step) -> Item(text, step, None))
                Trace(start, startText, Expr.List items)
        let listForm =
            // Setting the user state advances FParsec's state tag, so the error is this message
            // alone, without the expectations of the parsers that failed at the same position.
            let missingList = updateUserState id >>. fail "trace needs a list of steps after its start"
            let steps = listAtom <|> variableParser <|> missingList
            pipe2 (written equationParser) steps (fun (startText, start) steps -> Trace(start, startText, steps))
        keyword "trace" >>. ws >>. (pipelineForm <|> listForm)

    // f(x, y) = body. Built-in names can't be redefined, so `cos(x) = 1/2` stays an equation.
    let functionDefParser : Parser<Expr, ParseState> =
        let name =
            identifierString >>= fun n -> if isBuiltin n then fail "built-in function name" else preturn n
        let header = attempt ((name .>> ws) .>>. parameterList .>> str_ws "=")
        pipe2 header pipeline (fun (name, ps) body ->
            DefineFunction(name, ps, body))

    // x <- body. Only at the start of a line, like a definition. `<` is not an operator yet;
    // if comparisons are added, `<-` stays assignment and `x < -3` needs the space.
    let assignParser : Parser<Expr, ParseState> =
        let header = attempt (identifierString .>> ws .>> str_ws "<-")
        pipe2 header pipeline (fun name body -> Assign(name, body))

    // open x. A statement written alone on a line, as an assignment is.
    let openParser : Parser<Expr, ParseState> = keyword "open" >>. ws1 >>. identifierString |>> Open

    // undef unit widgets, undef units, list units. Statements written alone on a line, as open is.
    let unitCommandParser : Parser<Expr, ParseState> =
        let undef =
            keyword "undef" >>. ws1 >>.
                (keyword "units" >>% ClearUnits <|> (keyword "unit" >>. ws1 >>. unitName |>> RemoveUnit))
        let list = keyword "list" >>. ws1 >>. keyword "units" >>% ListUnits
        (undef <|> list) |>> UnitCommand

    // Definitions are recognised only at the start of a line, so `f(x) = 3` inside an
    // expression (e.g. after `solve for x in`) is an equation.
    statementRef.Value <- assignParser <|> openParser <|> unitCommandParser <|> functionDefParser <|> expr

    exprRef.Value <-
        pipe2 pipeline (opt outputModifierParser) (fun e modifierOpt ->
            match modifierOpt with
            | None -> e
            | Some (UnitMod u) -> ForcedUnitOutput(e, u)
            | Some (CompoundUnitMod units) -> ForcedCompoundUnitOutput(e, units)
            | Some FloatMod -> FormatFloat e
            | Some (EngMod n) -> FormatToEnglish(e, n))
 
let private lineParser = ws >>. statement .>> ws .>> eof

let rec private containsTrace expr =
    match expr with
    | Trace _ -> true
    | _ -> List.exists containsTrace (subexpressions expr)

/// A trace written inside another trace's start or steps. A trace reached through a variable or
/// a function call is a value, so the check reads only the written statement.
let rec private hasNestedTrace expr =
    match expr with
    | Trace(start, _, steps) -> containsTrace start || containsTrace steps
    | _ -> List.exists hasNestedTrace (subexpressions expr)

/// A syntax error. Line and column count within the statement, from 1.
type SyntaxError = { Message: string; Line: int64; Column: int64 }

/// The one parse implementation: the statement and the state after it, or a syntax error. A
/// nested trace has no parser position, so its error names the statement's first line.
let private runStatement (state: ParseState) (input: string) : Result<Expr * ParseState, SyntaxError> =
    match runParserOnString lineParser state "" input with
    | Success(result, _, _) when hasNestedTrace result ->
        Result.Error { Message = "a trace cannot contain another trace"; Line = 1L; Column = 1L }
    | Success(result, state', _) -> Result.Ok(result, state')
    | Failure(errorMsg, error, _) ->
        Result.Error { Message = errorMsg; Line = error.Position.Line; Column = error.Position.Column }

/// Parses one line starting from `state`, returning the result and the state after it.
let parseLine (state: ParseState) (input: string) : Expr * ParseState =
    match runStatement state input with
    | Result.Ok parsed -> parsed
    | Result.Error error -> failwith error.Message

let parseStateOf (env: Env) =
    { CustomUnits = Set.ofSeq env.CurrentCustomUnits
      CommaSeparatesArguments = false
      LineBreakIsSpace = false }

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

/// Parses one statement, which may span several physical lines joined with `\n`, against what
/// `env` has defined so far. A syntax error carries its position within the statement.
let parseStatement (env: Env) (input: string) : Result<Expr, SyntaxError> =
    if String.IsNullOrWhiteSpace (input.Trim()) then failwith "input is empty"
    else runStatement (parseStateOf env) input |> Result.map fst

/// Parses one statement against what `env` has defined so far. A syntax error comes back as `Error`.
let parse (env: Env) (input: string) : Result<Expr, string> =
    parseStatement env input |> Result.mapError (fun error -> error.Message)

/// A statement whose list is still open: its first physical line number, its lines so far with
/// the newest first, and the depth of open brackets.
type PendingStatement = { FirstLine: int; LinesNewestFirst: string list; Depth: int }

/// A complete statement: its first physical line number, its physical lines, and the lines
/// joined with `\n` for the parser.
type CompleteStatement = { FirstLine: int; Lines: string list; Joined: string }

type StatementRead =
    | Complete of CompleteStatement
    | Pending of PendingStatement

/// The bracket depth after one line. A bracket inside double-quoted text is text, and the quoted
/// state ends with the line, because a string literal cannot contain a line break.
let private depthAfter depth (line: string) =
    let step (depth, quoted) c =
        match c with
        | '"' -> depth, not quoted
        | '[' when not quoted -> depth + 1, quoted
        | ']' when not quoted -> depth - 1, quoted
        | _ -> depth, quoted
    Seq.fold step (depth, false) line |> fst

/// Adds the next physical line to the pending statement, or starts a statement at `lineNumber`
/// when none is pending. A newline ends the statement unless a list is still open. The reader
/// looks only at brackets and quotes, and syntax errors stay with the parser.
let readStatement (pending: PendingStatement option) (lineNumber: int) (line: string) : StatementRead =
    let first, earlier, depth =
        match pending with
        | Some statement -> statement.FirstLine, statement.LinesNewestFirst, statement.Depth
        | None -> lineNumber, [], 0
    let newestFirst = line :: earlier
    match depthAfter depth line with
    | stillOpen when stillOpen > 0 -> Pending { PendingStatement.FirstLine = first; LinesNewestFirst = newestFirst; Depth = stillOpen }
    | _ ->
        let lines = List.rev newestFirst
        Complete { CompleteStatement.FirstLine = first; Lines = lines; Joined = String.concat "\n" lines }

/// The error for a statement still pending at the end of input: its first line and the message.
let unclosedList (pending: PendingStatement) = pending.FirstLine, "the list is not closed"
