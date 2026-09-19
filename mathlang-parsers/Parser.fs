module SimpleSymbolics.MathLang.Parser

open System
open Prelude.Common 
open MathNet.Symbolics.Core
open MathNet.Symbolics 
open MathNet.Symbolics.Utils
open FParsec
open MathNet.Symbolics.NumberProperties
open System.Collections.Generic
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
        printfn "Downloading exchange rates. Please wait..."
        use client = new HttpClient()
        client.Timeout <- TimeSpan.FromSeconds(3.0) // Set timeout here
        let jsonString = client.GetStringAsync(url).Result
        use jsonDoc = JsonDocument.Parse(jsonString)
        let ratesProperty = jsonDoc.RootElement.GetProperty("rates")
        ratesProperty.Deserialize<Dictionary<string, float>>()
    with
    | ex ->
        printfn "An error occurred: %s" ex.Message
        new Dictionary<string, float>()

let depluralize (s: string) : string =
    // Basic canonicalization: widgets -> widget, meters -> meter, bytes -> byte, parties -> party
    if String.IsNullOrWhiteSpace s then s
    else
        let lower = s.ToLowerInvariant()
        if lower.EndsWith("ies") && s.Length > 3 then
            // parties -> party
            s.Substring(0, s.Length - 3) + "y"
        elif lower.EndsWith("ses") && s.Length > 3 then
            // sometimes words ending in "ses" should drop only the final 's'; keep conservative
            s.Substring(0, s.Length - 1)
        elif lower.EndsWith("s") && s.Length > 1 then
            // generic plural -> drop final 's'
            s.Substring(0, s.Length - 1)
        else s

let seenCustomUnits = Hashset<string>()
let userFunctions = Dictionary<string, string list * Expr>(StringComparer.OrdinalIgnoreCase)

let usdExchangeRates = getUsdExchangeRates () 
 
let tryGetCurrencyExchangeValue (target:string) =
    match usdExchangeRates.TryGetValue(target.ToUpperInvariant()) with
    | true, rate -> 1Q/Expression.fromDecimal(decimal rate)
    | _ -> Operators.undefined 


let unitPrefixes =
    [ "giga", Units.billion
      "mega", Units.million
      "kilo", 1000Q
      "milli", 1 / 1000Q
      "k", 1000Q
      "c", 1 / 100Q ]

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
      "bits", Bits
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
      "B", Bits
      "N", N ]

let unitStringsLookUp =
    unitStrings
    |> List.rev
    |> List.map (swap >> Pair.applyToLeft UnitExpr.BasicUnit)
    |> dict
    |> Dict

let basicScaledUnit =
    [ "bytes", (8Q, Bits)
      "byte", (8Q, Bits)
      "oz", (0.0625, LB)
      "inches", (1 / 12Q, Ft)
      "in", (1 / 12Q, Ft)
      "minutes", (60Q, S)
      "minute", (60Q, S)
      "hour", (3600Q, S)
      "hr", (3600Q, S)
      "day", (3600Q * 24, S)
      "week", (3600Q * 24 * 7, S)
      "month", (30.436875 * 24Q * 3600, S)
      "yr", (365.2425 * 24Q * 3600, S)
      "year", (365.2425 * 24Q * 3600, S)
      "ngn", (tryGetCurrencyExchangeValue "NGN", USD) 
      "gbp", (tryGetCurrencyExchangeValue "GBP", USD)
      "eur", (tryGetCurrencyExchangeValue "EUR", USD)
      "jpy", (tryGetCurrencyExchangeValue "JPY", USD)
      "mm", (1 / 1000Q, M) ] 

let allUnits =
    let postfix =
        [ for (s, u) in unitStrings -> depluralize s, UnitExpr.BasicUnit u
          for (s, (e, ut)) in basicScaledUnit -> depluralize s, UnitExpr.Scale(e, UnitExpr.BasicUnit ut) ]

    [ yield! postfix
      for (s, u) in postfix do
          for (prefix, num) in unitPrefixes do
              yield prefix + depluralize s, UnitExpr.Scale(num, u).Simplify() ]

let knownUnits = Dict.ofSeq allUnits
  
let ws = manySatisfy (fun c -> c = ' ' || c = '\t')

let ws1 : Parser<string,unit> = many1Satisfy (fun c -> c = ' ' || c = '\t')

let str_ws s = pstring s >>. ws
 
let defineUnitParser =
    pstring "defunit:" >>. ws >>. many1Satisfy isLetter
    |>> fun s ->
        let key = depluralize s
        seenCustomUnits.Add key |> ignore
        DefineUnit key
        
// Parser for simple non-basic units
let basicScaledUnitParser: Parser<UnitExpr, unit> =
    choice
        [ for (str, (multiplier, unit)) in basicScaledUnit ->
              stringCIReturn str (UnitExpr.Scale(multiplier, UnitExpr.BasicUnit unit)) ]

// Parser for basic units
let basicUnitParser: Parser<UnitExpr, unit> =
    choice
        [ for (str, unit) in unitStrings do
              if str.Length = 1 then
                  yield stringReturn str (UnitExpr.BasicUnit unit)
              else
                  yield stringCIReturn str (UnitExpr.BasicUnit unit) ]

// Parser for unit prefixes
let prefixParser: Parser<Expression, unit> =
    choice (
        unitPrefixes
        |> List.map (fun (prefix, multiplier) -> stringReturn prefix multiplier)
    )

// Forward reference for unitExpr parser
let unitExpr, unitExprRef = createParserForwardedToRef<UnitExpr, unit> ()

// Parser for prefixed units
let prefixedUnit =
    pipe2 (opt prefixParser) basicUnitParser (fun prefix unitexpr ->
        match prefix with
        | Some multiplier -> UnitExpr.Scale(multiplier, unitexpr)
        | None -> unitexpr)

let prefixedScaledUnit =
    pipe2 (opt prefixParser) basicScaledUnitParser (fun prefix unitexpr ->
        match prefix with
        | Some multiplier -> UnitExpr.Scale(multiplier, unitexpr)
        | None -> unitexpr)

let customUnitParser : Parser<UnitExpr, unit> =
    many1SatisfyL isLetter "custom unit"
    >>= fun s ->
        let key = depluralize s
        if knownUnits.ContainsKey key then fail "handled by known unit parser"
        elif seenCustomUnits.Contains key then preturn (UnitExpr.BasicUnit(Custom key))
        else fail "unknown custom unit"

// Read a complete name before looking it up, so plural units retain their powers.
let knownUnitName =
    many1SatisfyL isLetter "unit name"
    >>= fun name ->
        match knownUnits.TryGetValue (depluralize name) with
        | true, unit -> preturn unit
        | _ -> fail "unknown unit"

// Powers bind to either a named unit or a parenthesized unit expression.
let unitAtom =
    attempt knownUnitName
    <|> attempt (
        ((attempt prefixedScaledUnit)
         <|> prefixedUnit
         <|> basicScaledUnitParser
         <|> basicUnitParser)
        .>> notFollowedBy (satisfy isLetter))
    <|> customUnitParser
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
 
let simpleNumber: Parser<_, unit> =
    let signParser = opt (pchar '+' <|> pchar '-')
    let integerPartParser =
        many1Satisfy isDigit
        .>>. many (pchar '_' >>. many1Satisfy isDigit)
        |>> fun (first, rest) -> first + String.concat "" rest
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
        Number(Utils.ofFloat (Double.Parse(numberStr, System.Globalization.CultureInfo.InvariantCulture)))
    let integerNumber =
        pipe4 signParser integerPartParser fractionalPartParser exponentPartParser (fun signOpt intPart fracOpt expOpt ->
            let signStr = signOpt |> Option.map string |> Option.defaultValue ""
            let fracStr = defaultArg fracOpt ""
            let expStr = defaultArg expOpt ""
            let numberStr = signStr + intPart + fracStr + expStr
            if fracOpt.IsNone && expOpt.IsNone then
                Number(Expression.FromInteger(BigInteger.Parse(numberStr)))
            else
                buildFloat numberStr)
    let fractionalOnly =
        pipe3 signParser (pchar '.' >>. many1Satisfy isDigit) exponentPartParser (fun signOpt fracDigits expOpt ->
            let signStr = signOpt |> Option.map string |> Option.defaultValue ""
            let expStr = defaultArg expOpt ""
            let numberStr = signStr + "0." + fracDigits + expStr
            buildFloat numberStr)
    attempt fractionalOnly <|> integerNumber

let scaleFactors =
    [ "million", 1_000_000Q
      "billion", 1_000_000_000Q
      "trillion", 1_000_000_000_000Q
      "quadrillion", 1_000_000_000_000_000Q ]

// `attempt` gives the space back when no scale word follows, so `5 m` leaves ` m` for a unit.
let scaledNumber: Parser<_, unit> =
    let choices = List.map (fun (str, factor) -> stringCIReturn str factor) scaleFactors

    pipe2 simpleNumber (opt (attempt (ws >>. choice choices))) (fun num scaleOpt ->
        match num, scaleOpt with
        | Number n, Some scale -> Number(n * scale)
        | _ -> num)

// A number and the unit expression after it: `1000 m^3` is 1000 * (m^3). The unit stops before
// arithmetic, so `5 m^3 * 3 kg` is two quantities. Unit names include plural forms.
let numberWithUnit =
    pipe2 (scaledNumber .>> ws) (unitExpr .>> notFollowedBy (satisfy isLetter)) (fun num u -> UnitExpr(num, u))

let simpleNumberWithCustomUnit: Parser<_, unit> =
    pipe2
        (simpleNumber .>> ws)
        (many1SatisfyL isLetter "custom unit")
        (fun num unit ->
            let raw = unit.ToLowerInvariant()
            let key = depluralize unit
            let keyLower = key.ToLowerInvariant()
            let tryScale =
                scaleFactors
                |> List.tryPick (fun (label, factor) ->
                    if label.Equals(raw, StringComparison.OrdinalIgnoreCase)
                       || label.Equals(keyLower, StringComparison.OrdinalIgnoreCase) then
                        Some factor
                    else
                        None)
            match tryScale, num with
            | Some factor, Number n -> Number(n * factor)
            | Some _, _ -> num
            | None, _ ->
                if knownUnits.ContainsKey key then
                    UnitExpr(num, knownUnits[key])
                else
                    seenCustomUnits.Add key |> ignore
                    UnitExpr(num, UnitExpr.BasicUnit(Custom key)))
 
let identifierString: Parser<string, unit> =
    many1Satisfy2L isLetter (fun c -> isLetter c || isDigit c || c = '_') "identifier"

let variableParser: Parser<Expr, unit> =
    identifierString
    |>> (Expression.Symbol >> Variable)

// A variable, optionally followed by a unit: `a kg`.
let variableWithUnit : Parser<Expr, unit> =
    variableParser >>= fun var ->
        (attempt (ws1 >>. unitExpr |>> fun u -> UnitExpr(var, u))) <|> preturn var

let numberWithCustomUnit: Parser<_, unit> =
    pipe2
        (scaledNumber .>> ws) // Parse a floating-point number followed by optional spaces
        (many1SatisfyL isLetter "custom unit") // Parse one or more letters
        (fun num unit ->
            let key = depluralize unit
            if knownUnits.ContainsKey key then
                UnitExpr(num, knownUnits[key])
            else
                seenCustomUnits.Add key |> ignore
                UnitExpr(num, UnitExpr.BasicUnit(Custom key)))

let private unary (f: Expression -> Expression) =
    { MinArgs = 1; MaxArgs = 1; Apply = List.exactlyOne >> f }

let private roundBuiltin =
    function
    | [ e ] -> Rational.round e
    | [ e; Expression.Number n ] when n.IsInteger -> Rational.round(e, int n.Numerator)
    | _ -> failwith "round: the precision must be an integer, as in round(x, 3)"

let private factorPolynomial x p =
    Solving.Polynomial.factor x p |> fst |> Option.defaultValue p

// An integer gets its prime factorization; a polynomial gets its rational linear factors.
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
        | _ -> failwith "factor: the expression has more than one variable; name one, as in factor(p, x)"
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
              "simplify", unary Expression.simplify
              "expand", unary Algebraic.expand
              "floor", unary floor
              "ceil", unary ceil
              "round", { MinArgs = 1; MaxArgs = 2; Apply = roundBuiltin }
              // integers only; Undefined otherwise
              "gcd", { MinArgs = 2; MaxArgs = Int32.MaxValue; Apply = Numbers.gcd }
              "lcm", { MinArgs = 2; MaxArgs = Int32.MaxValue; Apply = Numbers.lcm }
              "factor", { MinArgs = 1; MaxArgs = 2; Apply = factorBuiltin } ],
        StringComparer.OrdinalIgnoreCase)

let isBuiltin name = builtins.ContainsKey name

let applyBuiltin name (args: Expression list) =
    let b = builtins[name]
    let n = List.length args

    if n < b.MinArgs || n > b.MaxArgs then
        let expected =
            if b.MinArgs = b.MaxArgs then
                sprintf "%d argument%s" b.MinArgs (if b.MinArgs = 1 then "" else "s")
            elif b.MaxArgs = Int32.MaxValue then sprintf "at least %d arguments" b.MinArgs
            else sprintf "%d to %d arguments" b.MinArgs b.MaxArgs
        failwithf "%s expects %s, got %d" name expected n

    b.Apply args

// Every call, built-in or user-defined, is name(arg, ...). Arguments are full expressions.
let argList : Parser<Expr list, unit> =
    between (str_ws "(") (pstring ")") (sepBy1 (expr .>> ws) (str_ws ","))

let callParser : Parser<Expr, unit> =
    pipe2 (identifierString .>> ws) argList (fun name args ->
        if isBuiltin name then FunctionCall(name, args) else UserFunctionCall(name, args))

let solveForParser: Parser<Expr, unit> =
    skipStringCI "solve"
    >>. ws1
    >>. skipStringCI "for"
    >>. ws1
    >>. pipe2 variableParser (ws >>. skipStringCI "in" >>. ws >>. expr) (fun v e -> SolveFor(v, e))

let solveForAltParser: Parser<Expr, unit> =
    skipStringCI "solveFor"
    >>. ws1
    >>. pipe2 variableParser (ws1 >>. expr) (fun v e -> SolveFor(v, e))

let logParser =
    pstring "log" >>. str_ws "_" >>. (variableParser <|> simpleNumber)
    .>> str_ws "("
    .>>. expr
    .>> str_ws ")"
    |>> fun (base_, arg) -> Log(base_, arg)

let parens : Parser<Expr, unit> =
    let openParen  = pstring "(" >>. ws
    let closeParen = ws >>. pstring ")"
    pipe2
        (between openParen closeParen expr)
        (opt (attempt (ws >>. unitExpr)))
        (fun expr unitexpr ->
            match unitexpr with
            | Some u -> UnitExpr(expr, u)
            | None -> expr)

// Replace the previous standaloneUnitAsOne with a unitExpr-based version
let standaloneUnitAsOne : Parser<Expr, unit> =
    // Try to interpret a bare unit expression as an implicit 1 * unit.
    // This supports composite units too (e.g., kg*m/s^2).
    unitExpr
    |>> fun u -> UnitExpr(Number (Expression.FromInteger 1I), u)

let choices: Parser<Expr, unit> =
    choice
        [ attempt defineUnitParser
          attempt solveForParser
          attempt solveForAltParser
          attempt logParser
          attempt (callParser .>> ws)
          attempt (parens .>> ws)
          attempt (numberWithUnit .>> ws)
          attempt (numberWithCustomUnit .>> ws)
          attempt (simpleNumberWithCustomUnit .>> ws)
          attempt (standaloneUnitAsOne .>> ws)
          attempt (variableWithUnit .>> ws)
          attempt (scaledNumber .>> ws)
          simpleNumber .>> ws ]
 
let powchoices: Parser<Expr, unit> =
    choice
        [ attempt logParser
          attempt (callParser .>> ws)
          attempt (parens .>> ws)
          attempt (variableParser .>> ws)
          attempt (scaledNumber .>> ws)
          simpleNumber .>> ws ]

let addOp: Parser<_, unit> = ws >>. str_ws "+" >>% Add
let subOp: Parser<_, unit> = ws >>. str_ws "-" >>% Subtract
let mulOp: Parser<_, unit> = ws >>. str_ws "*" >>% Multiply
let divOp: Parser<_, unit> = ws >>. str_ws "/" >>% Divide
let powOp: Parser<_, unit> = pstring "^" >>% Power

let term =
    pipe2 choices (opt (powOp >>. powchoices)) (fun baseexpr exp ->
        match exp with
        | Some e -> Power(baseexpr, e)
        | None -> baseexpr)

// Parser for unit output specification
let unitOutputParser = str_ws ":" >>. unitExpr
  
let compoundUnitParser : Parser<UnitExpr list, unit> =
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
 
let outputModifierParser : Parser<OutputModifier, unit> =
    str_ws ":" >>.
        (attempt floatModifier
         <|> attempt engModifier
         <|> attempt (compoundUnitParser |>> CompoundUnitMod)  // try compound first
         <|> (unitExpr |>> UnitMod))

let opApply op a b = op (a, b)

// Parse multiplication and division
let factor = chainl1 term (mulOp <|> divOp |>> opApply)

// A whole line: a function definition or an expression.
let statement, statementRef = createParserForwardedToRef<Expr, unit> ()

// Parse addition and subtraction
do
    let arithmetic = chainl1 factor (addOp <|> subOp |>> opApply)

    let equationParser =
        pipe2 arithmetic (opt (ws >>. pchar '=' >>. ws >>. arithmetic)) (fun left rightOpt ->
            match rightOpt with
            | Some right -> Equation(left, right)
            | None -> left)

    // f(x, y) = body. Built-in names can't be redefined, so `cos(x) = 1/2` stays an equation.
    let functionDefParser : Parser<Expr, unit> =
        let name =
            identifierString >>= fun n -> if isBuiltin n then fail "built-in function name" else preturn n
        let parameters = between (str_ws "(") (str_ws ")") (sepBy1 (identifierString .>> ws) (str_ws ","))
        pipe3 (name .>> ws) parameters (pchar '=' >>. ws >>. arithmetic) (fun name ps body ->
            DefineFunction(name, ps, body))

    // Definitions are recognised only at the start of a line, so `f(x) = 3` inside an
    // expression (e.g. after `solve for x in`) is an equation.
    statementRef.Value <- attempt functionDefParser <|> expr

    exprRef.Value <-
        pipe2 equationParser (opt outputModifierParser) (fun e modifierOpt ->
            match modifierOpt with
            | None -> e
            | Some (UnitMod u) -> ForcedUnitOutput(e, u)
            | Some (CompoundUnitMod units) -> ForcedCompoundUnitOutput(e, units)
            | Some FloatMod -> FormatFloat e
            | Some (EngMod n) -> FormatToEnglish(e, n))
 
// Parse the input
let parse (input:string) =
    if String.IsNullOrWhiteSpace (input.Trim()) then
        failwith "input is empty"
    else
        match run (ws >>. statement .>> ws .>> eof) input with
        | Success(result, _, _) -> Result.Ok result
        | Failure(errorMsg, _, _) -> Result.Error errorMsg

// Simple line-based multi-parse: ignore blank/whitespace-only lines, parse each remaining line independently.
let mparse (input:string) =
    if String.IsNullOrWhiteSpace input then
        []
    else
        // Normalize line endings, split, drop blanks
        input.Replace("\r\n", "\n").Split('\n')
        |> Array.map (fun l -> l.TrimEnd())          // keep leading spaces if meaningful for future, trim end only
        |> Array.filter (fun l -> l.Trim() <> "")    // drop blank / whitespace-only lines
        |> Array.map (fun line ->
            match run (ws >>. statement .>> ws .>> eof) line with
            | Success(result, _, _) -> result
            | Failure(msg, _, _) -> failwithf "Line parse error: %s\nLine: %s" msg line)
        |> Array.toList
