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

// Parser for unit power
let unitPower =
    pipe2
        ((attempt prefixedScaledUnit)
         <|> prefixedUnit
         <|> basicScaledUnitParser
         <|> basicUnitParser
         <|> customUnitParser)
        (opt (pstring "^" >>. pint32))
        (fun unitexpr exp ->
            match exp with
            | Some e -> UnitExpr.Power(unitexpr, e)
            | None -> unitexpr)

// Parser for basic unit or unit in parentheses
let unitTerm = unitPower <|> (between (str_ws "(") (str_ws ")") unitExpr)

// Build the unitExpr parser
do
    unitExprRef
    := let multiply = str_ws "*" >>% fun x y -> UnitExpr.Multiply(x, y) in
       let divide = str_ws "/" >>% fun x y -> UnitExpr.Divide(x, y) in
       chainl1 unitTerm (multiply <|> divide)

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

let scaledNumber: Parser<_, unit> =
    let choices = List.map (fun (str, factor) -> stringCIReturn str factor) scaleFactors

    pipe2 simpleNumber (opt (ws >>. choice choices)) (fun num scaleOpt ->
        match num, scaleOpt with
        | Number n, Some scale -> Number(n * scale)
        | _ -> num)

let numberWithUnit =
    pipe2 (scaledNumber .>> ws) (opt (unitExpr .>> ws)) (fun num unit ->
        match unit with
        | Some u -> UnitExpr(num, u)
        | None -> num)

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

let tokenStartAfterSpace (c: char) =
    isLetter c || isDigit c || c = '(' || c = '.' || c = '_'

// Parse a variable followed by a unit ONLY if the token after whitespace is a unit.
// If there is whitespace and another “expression-looking token” after it (like `x`),
// fail so other parsers (like user function application) can handle it.
let variableWithUnit : Parser<Expr, unit> =
    variableParser >>= fun var ->
        (attempt (ws1 >>. unitExpr |>> fun u -> UnitExpr(var, u)))
        <|> (notFollowedBy (ws1 >>. satisfy tokenStartAfterSpace) >>% var)

let variableBare : Parser<Expr, unit> =
    variableParser .>> notFollowedBy (ws1 >>. satisfy tokenStartAfterSpace)

let numberWithCustomUnit: Parser<_, unit> =
    pipe2
        (scaledNumber .>> ws) // Parse a floating-point number followed by optional spaces
        (many1SatisfyL isLetter "custom unit") // Parse one or more letters
        (fun num unit ->
            if knownUnits.ContainsKey(depluralize unit) then
                UnitExpr(num, knownUnits[depluralize unit])
            else
                UnitExpr(num, UnitExpr.BasicUnit(Custom(depluralize unit)))) // Combine the parsed number and unit into a tuple

let functionNames =
    [ "cos"; "sin"; "tan"; "ln"; "expand"; "exp"; "sqrt"; "simplify"; "floor"; "ceil" ]

let functionCallToExpressionFn =
    function
    | "cos" -> Expression.Cos
    | "sin" -> Expression.Sin
    | "tan" -> Expression.Tan
    | "ln" -> Expression.Ln
    | "exp" -> Expression.Exp
    | "sqrt" -> Expression.Sqrt
    | "simplify" -> Expression.simplify
    | "expand" -> Algebraic.expand
    | "floor" -> floor
    | "ceil" -> ceil
    | _ -> failwith "function not supported"
 
let functionParser =
    choice
        [ for name in functionNames do
              yield
                  (stringCIReturn name name .>> ws)
                  >>. between (str_ws "(") (str_ws ")") expr
                  |>> fun arg -> FunctionCall(name, arg) ] 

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
 
let roundParser : Parser<Expr, unit> =
    let openParen  = str_ws "("
    let closeParen = str_ws ")"
    skipStringCI "round"
    >>. openParen
    >>. pipe2
            (expr .>> ws)                                   // inner expression
            (opt (pchar ',' >>. ws >>. pint32 .>> ws))      // optional , precision
            (fun e precision -> Round(e, precision))
    .>> closeParen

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

let variableWithUnitArg : Parser<Expr, unit> =
    pipe2 variableParser (opt (attempt (ws1 >>. unitExpr))) (fun var unit ->
        match unit with
        | Some u -> UnitExpr(var, u)
        | None -> var)

// Tight versions for use inside user-function arguments.
// Key rule: DO NOT consume whitespace AFTER ')', so the ws1 separator can see it.
let parensArg : Parser<Expr, unit> =
    let openParen  = pstring "(" >>. ws
    let closeParen = ws >>. pstring ")"
    pipe2
        (between openParen closeParen expr)
        (opt (attempt (ws1 >>. unitExpr)))
        (fun expr unitexpr ->
            match unitexpr with
            | Some u -> UnitExpr(expr, u)
            | None -> expr)

let roundParserArg : Parser<Expr, unit> =
    let openParen  = pstring "(" >>. ws
    let closeParen = ws >>. pstring ")"
    skipStringCI "round"
    >>. openParen
    >>. pipe2
            (expr .>> ws)
            (opt (pchar ',' >>. ws >>. pint32 .>> ws))
            (fun e precision -> Round(e, precision))
    .>> closeParen

let functionParserArg : Parser<Expr, unit> =
    choice
        [ for name in functionNames do
              yield
                  (stringCIReturn name name .>> ws)
                  >>. between (pstring "(" >>. ws) (ws >>. pstring ")") expr
                  |>> fun arg -> FunctionCall(name, arg) ]

let logParserArg : Parser<Expr, unit> =
    let openParen  = pstring "(" >>. ws
    let closeParen = ws >>. pstring ")"
    pstring "log" >>. str_ws "_" >>. (variableParser <|> simpleNumber)
    .>> openParen
    .>>. expr
    .>> closeParen
    |>> fun (base_, arg) -> Log(base_, arg)

let argAtom : Parser<Expr, unit> =
    choice
        [ attempt roundParserArg
          attempt functionParserArg
          attempt logParserArg
          attempt parensArg
          attempt numberWithCustomUnit
          attempt simpleNumberWithCustomUnit
          attempt standaloneUnitAsOne
          attempt variableWithUnitArg
          attempt variableParser
          attempt scaledNumber
          simpleNumber ]

let userFunctionCallParser : Parser<Expr, unit> =
    pipe2
        identifierString
        (ws1 >>. notFollowedBy unitExpr >>. sepBy1 argAtom ws1)
        (fun name args -> UserFunctionCall(name, args))
 
let choices: Parser<Expr, unit> =
    choice
        [ attempt defineUnitParser
          attempt solveForParser
          attempt solveForAltParser
          attempt roundParser
          attempt functionParser
          attempt logParser
          attempt userFunctionCallParser
          attempt (parens .>> ws)
          attempt (numberWithCustomUnit .>> ws)
          attempt (simpleNumberWithCustomUnit .>> ws)
          attempt standaloneUnitAsOne
          attempt (variableWithUnit .>> ws)
          attempt (variableBare .>> ws)
          attempt (scaledNumber .>> ws)
          simpleNumber .>> ws ]
 
let powchoices: Parser<Expr, unit> =
    choice
        [ attempt functionParser
          attempt logParser
          attempt (parens .>> ws)
          attempt (variableBare .>> ws)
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

// Parse addition and subtraction
do
    let arithmetic = chainl1 factor (addOp <|> subOp |>> opApply)

    let equationParser =
        pipe2 arithmetic (opt (ws >>. pchar '=' >>. ws >>. arithmetic)) (fun left rightOpt ->
            match rightOpt with
            | Some right -> Equation(left, right)
            | None -> left)

    let functionDefParser : Parser<Expr, unit> =
        pipe2
            (pipe2 identifierString (many1 (attempt (ws1 >>. identifierString))) (fun name ps -> name, ps))
            (ws >>. pchar '=' >>. ws >>. arithmetic)
            (fun (name, ps) body -> DefineFunction(name, ps, body))

    let topLevel =
        attempt functionDefParser <|> equationParser

    exprRef.Value <-
        pipe2 topLevel (opt outputModifierParser) (fun e modifierOpt ->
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
        match run (ws >>. expr .>> ws .>> eof) input with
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
            match run (ws >>. expr .>> ws .>> eof) line with
            | Success(result, _, _) -> result
            | Failure(msg, _, _) -> failwithf "Line parse error: %s\nLine: %s" msg line)
        |> Array.toList
          
