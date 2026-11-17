#r "nuget: FParsec, 1.1.1"
#r "nuget: FSharp.Data.Adaptive, 1.2.16"
#I @"C:\Users\cybernetic\Jupyter-Notebooks"
#load "maths-repl.fsx"

open System
open Prelude.Common
open MathNet.Numerics
open MathNet.Symbolics.Core
open MathNet.Symbolics
open MathNet.Symbolics.Core.Vars
open MathNet.Symbolics.Utils
open FParsec
open FSharp.Data.Adaptive
open MathNet.Symbolics.NumberProperties
open System.Collections.Generic
open System.Net.Http
open System.Text.Json

type PhysicsUnits =
    | Mass
    | Length
    | Time
    | Force
    | Energy
    | Power
    | Volume
    | Information
    | Currency
    | Unitless

type UnitTypes =
    | M
    | S
    | G
    | LB
    | Ft
    | L
    | N
    | J
    | W
    | USD
    | Bits
    | Unitless
    | Custom of string 
    override this.ToString() =
        match this with
        | M -> "m"
        | S -> "s"
        | G -> "g"
        | LB -> "lb"
        | Ft -> "ft"
        | L -> "L"
        | W -> "W"
        | N -> "N"
        | J -> "J"
        | USD -> "usd"
        | Bits -> "bits"
        | Unitless -> "unitless"
        | Custom s -> s

// Compound unit expression
[<RequireQualifiedAccess>]
type UnitExpr =
    | BasicUnit of UnitTypes
    | Multiply of UnitExpr * UnitExpr
    | Divide of UnitExpr * UnitExpr
    | Power of UnitExpr * int
    | Scale of Expression * UnitExpr 
    member this.Simplify() =
        let rec simplify =
            function
            | Scale(s1, Scale(s2, u)) -> Scale(s1 * s2, simplify u)
            | Scale(s, u) -> Scale(s, simplify u)
            | Multiply(u1, u2) -> Multiply(simplify u1, simplify u2)
            | Divide(u1, u2) -> Divide(simplify u1, simplify u2)
            | Power(u, n) -> Power(simplify u, n)
            | u -> u

        simplify this

// Define the expression type
type Expr = 
    | Number of Expression
    | UnitExpr of Expr * UnitExpr
    | ForcedUnitOutput of Expr * UnitExpr
    | ForcedCompoundUnitOutput of Expr * UnitExpr list 
    | DefineUnit of string
    | Add of Expr * Expr
    | Subtract of Expr * Expr
    | Variable of Expression
    | Multiply of Expr * Expr
    | Divide of Expr * Expr
    | Power of Expr * Expr
    | FunctionCall of string * Expr list
    | Simplify of SimplificationLevel * Expr
    | Log of Expr * Expr
    | FormatFloat of Expr
    | SolveFor of Expr * Expr          
    | Differential of Expr * Expr 
    | Equation of Expr * Expr        
    | FormatToEnglish of Expr * int option 
    | DefineFunction of string * string list * Expr
    | UserFunctionCall of string * Expr list
    | Assign of string * Expr

/// A built-in function: the range of argument counts it accepts, and its implementation.
type Builtin =
    { MinArgs: int
      MaxArgs: int
      Apply: Expression list -> Expression }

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

/// Everything a document has defined: variables, functions and custom units. Bindings are
/// stored unevaluated and looked up when a result is computed, so a result that mentions `x`
/// depends on whatever `x <- ...` currently says. The collections are adaptive, and each name
/// gets one cached adaptive lookup, so a result built by `evalLive` depends only on the names
/// it read and re-runs when one of them changes. Function names are case-insensitive.
type Env private (vars: cmap<string, Expr>, funs: cmap<string, string list * Expr>, units: cset<string>) =
    let varLookups = Dictionary<string, aval<Expr option>>()
    let funLookups = Dictionary<string, aval<(string list * Expr) option>>()
    let unitLookups = Dictionary<string, aval<bool>>()
    let cached (table: Dictionary<string, 'a>) key (make: string -> 'a) =
        match table.TryGetValue key with
        | true, v -> v
        | _ ->
            let v = make key
            table.[key] <- v
            v
    static member Create() = Env(cmap (), cmap (), cset ())

    member _.Var(name: string) : aval<Expr option> = cached varLookups name (fun k -> AMap.tryFind k vars)
    member _.Fun(name: string) : aval<(string list * Expr) option> =
        cached funLookups (name.ToLowerInvariant()) (fun k -> AMap.tryFind k funs)
    member _.IsCustomUnit(name: string) : aval<bool> = cached unitLookups name (fun k -> ASet.contains k units)

    /// Snapshots, for work that must not register dependencies (the cycle check, seeding a parse).
    member _.CurrentVars = AMap.force vars
    member _.CurrentFun(name: string) = HashMap.tryFind (name.ToLowerInvariant()) (AMap.force funs)
    member _.CurrentCustomUnits = ASet.force units

    member _.Assign(name: string, body: Expr) = transact (fun () -> vars.[name] <- body)
    member _.Define(name: string, ps: string list, body: Expr) =
        transact (fun () -> funs.[name.ToLowerInvariant()] <- (ps, body))
    //TODO: Env needs operations to clear all custom units, remove a specific custom unit, and list the custom units.
    member _.AddCustomUnits(names: seq<string>) =
        let fresh = names |> Seq.filter (fun n -> not (units.Contains n)) |> Seq.toList
        if not fresh.IsEmpty then transact (fun () -> for n in fresh do units.Add n |> ignore)

/// What the evaluator sees while computing one result. The lookups go through the adaptive
/// token the result is being built with, which is what records its dependencies.
type Scope =
    { Var: string -> Expr option
      Fun: string -> (string list * Expr) option
      IsCustomUnit: string -> bool }

/// State threaded through a parse: the custom units known so far, seeded from the `Env` and
/// extended by `defunit:` and by `2 widgets` as the parse goes, so later text on the same
/// line or a later line of the same batch can use `widget` as a unit.
type ParseState = { CustomUnits: Set<string> }

let addCustomUnit key : Parser<unit, ParseState> =
    updateUserState (fun st -> { st with CustomUnits = Set.add key st.CustomUnits })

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
      "G", Units.billion
      "M", Units.million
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
      "B", (8Q, Bits)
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

let ws1 : Parser<string, ParseState> = many1Satisfy (fun c -> c = ' ' || c = '\t')

let str_ws s = pstring s >>. ws
 
let defineUnitParser =
    pstring "defunit:" >>. ws >>. many1Satisfy isLetter
    >>= fun s ->
        let key = depluralize s
        addCustomUnit key >>% DefineUnit key
        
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

// Parser for unit prefixes
let prefixParser: Parser<Expression, ParseState> =
    choice (
        unitPrefixes
        |> List.map (fun (prefix, multiplier) -> stringReturn prefix multiplier)
    )

// Forward reference for unitExpr parser
let unitExpr, unitExprRef = createParserForwardedToRef<UnitExpr, ParseState> ()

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

let customUnitParser : Parser<UnitExpr, ParseState> =
    many1SatisfyL isLetter "custom unit"
    >>= fun s ->
        let key = depluralize s
        getUserState >>= fun st ->
            if knownUnits.ContainsKey key then fail "handled by known unit parser"
            elif Set.contains key st.CustomUnits then preturn (UnitExpr.BasicUnit(Custom key))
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
 
let simpleNumber: Parser<_, ParseState> =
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
let scaledNumber: Parser<_, ParseState> =
    let choices = List.map (fun (str, factor) -> stringCIReturn str factor) scaleFactors

    pipe2 simpleNumber (opt (attempt (ws >>. choice choices))) (fun num scaleOpt ->
        match num, scaleOpt with
        | Number n, Some scale -> Number(n * scale)
        | _ -> num)

// A number and the unit expression after it: `1000 m^3` is 1000 * (m^3). The unit stops before
// arithmetic, so `5 m^3 * 3 kg` is two quantities. Unit names include plural forms.
let numberWithUnit =
    pipe2 (scaledNumber .>> ws) (unitExpr .>> notFollowedBy (satisfy isLetter)) (fun num u -> UnitExpr(num, u))

let simpleNumberWithCustomUnit: Parser<_, ParseState> =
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
            | Some factor, Number n -> preturn (Number(n * factor))
            | Some _, _ -> preturn num
            | None, _ ->
                if knownUnits.ContainsKey key then
                    preturn (UnitExpr(num, knownUnits[key]))
                else
                    addCustomUnit key >>% UnitExpr(num, UnitExpr.BasicUnit(Custom key)))
    >>= id
 
let identifierString: Parser<string, ParseState> =
    many1Satisfy2L isLetter (fun c -> isLetter c || isDigit c || c = '_') "identifier"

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
        (many1SatisfyL isLetter "custom unit") // Parse one or more letters
        (fun num unit -> num, depluralize unit)
    >>= fun (num, key) ->
        if knownUnits.ContainsKey key then preturn (UnitExpr(num, knownUnits[key]))
        else addCustomUnit key >>% UnitExpr(num, UnitExpr.BasicUnit(Custom key))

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
let argList : Parser<Expr list, ParseState> =
    between (str_ws "(") (pstring ")") (sepBy1 (expr .>> ws) (str_ws ","))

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
    str_ws "(" >>. notFollowedByL (pchar ')') arity >>. expr .>> ws
    >>= fun body ->
        (pchar ')' >>% Simplify(SimplificationLevel.Default, body))
        <|> (str_ws "," >>. (simplifyMode <?> "simplify mode: light, full, or fuller") .>> ws
             .>> (pchar ')' <?> arity) |>> fun level -> Simplify(level, body))
        <?> arity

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
    skipStringCI "solve"
    >>. ws1
    >>. skipStringCI "for"
    >>. ws1
    >>. pipe2 variableParser (ws >>. skipStringCI "in" >>. ws >>. expr) (fun v e -> SolveFor(v, e))

let solveForAltParser: Parser<Expr, ParseState> =
    skipStringCI "solveFor"
    >>. ws1
    >>. pipe2 variableParser (ws1 >>. expr) (fun v e -> SolveFor(v, e))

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
        (between openParen closeParen expr)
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

let choices: Parser<Expr, ParseState> =
    choice
        [ attempt defineUnitParser
          attempt differentialParser
          attempt solveForParser
          attempt solveForAltParser
          attempt logParser
          callParser .>> ws
          attempt (parens .>> ws)
          attempt (numberWithUnit .>> ws)
          attempt (numberWithCustomUnit .>> ws)
          attempt (simpleNumberWithCustomUnit .>> ws)
          attempt (standaloneUnitAsOne .>> ws)
          attempt (variableWithUnit .>> ws)
          attempt (scaledNumber .>> ws)
          simpleNumber .>> ws ]

let powchoices: Parser<Expr, ParseState> =
    choice
        [ attempt logParser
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

let term =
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

// A whole line: a function definition or an expression.
let statement, statementRef = createParserForwardedToRef<Expr, ParseState> ()

// Parse addition and subtraction
do
    let arithmetic = chainl1 factor (addOp <|> subOp |>> opApply)
    derivativeBodyRef.Value <- arithmetic

    // A trailing ? evaluates derivative notation in the whole arithmetic expression.
    let evaluatedArithmetic =
        pipe2 arithmetic (opt (pchar '?' .>> ws)) (fun body evaluate ->
            if evaluate.IsSome then FunctionCall("eval", [body]) else body)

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
        pipe3 (name .>> ws) parameters (pchar '=' >>. ws >>. evaluatedArithmetic) (fun name ps body ->
            DefineFunction(name, ps, body))

    // x <- body. Only at the start of a line, like a definition. `<` is not an operator yet;
    // if comparisons are added, `<-` stays assignment and `x < -3` needs the space.
    let assignParser : Parser<Expr, ParseState> =
        pipe2 (identifierString .>> ws) (pstring "<-" >>. ws >>. evaluatedArithmetic) (fun name body -> Assign(name, body))

    // Definitions are recognised only at the start of a line, so `f(x) = 3` inside an
    // expression (e.g. after `solve for x in`) is an equation.
    statementRef.Value <- attempt assignParser <|> attempt functionDefParser <|> expr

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

let parseStateOf (env: Env) = { CustomUnits = Set.ofSeq env.CurrentCustomUnits }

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

/// The environment the rest of this script works in.
let env = Env.Create()
let parse (input: string) = parseIn env input
let mparse (input: string) = mparseIn env input
          
let pow10ToPrefix n =
    let p = BigRational.floor (BigRational.log10 n)
    match p with
    | i when i = 0I -> Some ""
    | i when i = 1I -> Some "deca"
    | i when i = 2I -> Some "hecto"
    | i when i = 3I -> Some "kilo"
    | i when i = 6I -> Some "mega"
    | i when i = 9I -> Some "giga"
    | i when i = 12I -> Some "tera"
    | i when i = 15I -> Some "peta"
    | i when i = 18I -> Some "exa"
    | i when i = 21I -> Some "zetta"
    | i when i = -1I -> Some "deci"
    | i when i = -2I -> Some "centi"
    | i when i = -3I -> Some "milli"
    | i when i = -6I -> Some "micro"
    | i when i = -9I -> Some "nano"
    | i when i = -12I -> Some "pico"
    | _ -> None

let basicUnitTypeToUnit =
    function
    | UnitTypes.M -> Units.meter
    | UnitTypes.S -> Units.sec
    | UnitTypes.G -> Units.gram
    | UnitTypes.LB -> Units.lb
    | UnitTypes.Ft -> Units.ft
    | UnitTypes.L -> Units.liter
    | UnitTypes.N -> Units.N
    | UnitTypes.J -> Units.J
    | UnitTypes.W -> Units.W
    | UnitTypes.Unitless -> Units.unitless
    | UnitTypes.USD -> Units.usd
    | UnitTypes.Bits -> Units.bits
    | UnitTypes.Custom s -> Units.Units(depluralize s, s)
    | _ -> failwith "unit type not supported"

let rec unitExprToUnits =
    function
    | UnitExpr.BasicUnit u -> basicUnitTypeToUnit u
    | UnitExpr.Scale(multiplier, UnitExpr.BasicUnit u) -> basicUnitTypeToUnit u * multiplier
    | UnitExpr.Scale(multiplier, u) -> unitExprToUnits u * multiplier
    | UnitExpr.Multiply(u1, u2) -> unitExprToUnits u1 * unitExprToUnits u2
    | UnitExpr.Divide(u1, u2) -> unitExprToUnits u1 / unitExprToUnits u2
    | UnitExpr.Power(u, n) -> unitExprToUnits u ** n

let rec unitExprToSymbolicUnits =
    function
    | UnitExpr.BasicUnit u -> Units.UnitsExpr.Val(basicUnitTypeToUnit u)
    | UnitExpr.Scale(multiplier, UnitExpr.BasicUnit u) -> Units.UnitsExpr.Val(basicUnitTypeToUnit u * multiplier)
    | UnitExpr.Scale(multiplier, u) -> Units.UnitsExpr.Mul(Units.UnitsExpr.Const multiplier, unitExprToSymbolicUnits u)
    | UnitExpr.Multiply(u1, u2) ->
        let u1' = unitExprToSymbolicUnits u1
        let u2' = unitExprToSymbolicUnits u2
        Units.UnitsExpr.Mul(u1', u2')
    | UnitExpr.Divide(u1, u2) ->
        let u1' = unitExprToSymbolicUnits u1
        let u2' = unitExprToSymbolicUnits u2
        Units.UnitsExpr.Div(u1', u2')
    | UnitExpr.Power(u, n) ->
        let u' = unitExprToSymbolicUnits u
        Units.UnitsExpr.Pow(u', Units.UnitsExpr.Const n)

/// The physical quantity a unit measures, when it is one of the built-in ones; a custom unit
/// has no known quantity.
let unitTypesToPhysicsUnits =
    function
    | UnitExpr.BasicUnit M -> Some Length
    | UnitExpr.BasicUnit S -> Some Time
    | UnitExpr.BasicUnit G -> Some Mass
    | UnitExpr.BasicUnit L -> Some Volume
    | UnitExpr.BasicUnit LB -> Some Mass
    | UnitExpr.BasicUnit Ft -> Some Length
    | UnitExpr.BasicUnit N -> Some Force
    | UnitExpr.BasicUnit J -> Some Energy
    | UnitExpr.BasicUnit W -> Some PhysicsUnits.Power
    | UnitExpr.BasicUnit Bits -> Some Information
    | UnitExpr.Power(UnitExpr.BasicUnit M, 3) -> Some Volume
    | UnitExpr.BasicUnit USD -> Some Currency
    | UnitExpr.BasicUnit Unitless -> Some PhysicsUnits.Unitless
    | _ -> None

/// " (Length)" after a quantity, or nothing for a unit with no known quantity.
let physicsTerm u =
    match unitTypesToPhysicsUnits u with
    | Some p -> $" ({p})"
    | None -> ""

let currencyCodeToSymbol = function 
    | "usd" -> "$"
    | "eur" -> "€"
    | "gbp" -> "£"
    | "jpy" -> "¥"
    | "ngn" -> "₦"
    | code -> code 

let scaledUnitLookUp = 
    basicScaledUnit 
    |> List.map (fun (lbl, (scale, baseunit)) -> 
        // B is an input alias; byte is the canonical display name regardless of alias order.
        let lbl = if baseunit = Bits && scale = 8Q then "byte" else lbl
        UnitExpr.Scale(scale, UnitExpr.BasicUnit baseunit), lbl) 
    |> Dict.ofSeq

scaledUnitLookUp.MergeWith(konst, unitStringsLookUp)

// First declared alias wins: full names precede abbreviations in allUnits.
// Normalize keys exactly as conversion targets are normalized.
let knownUnitLabels =
    allUnits
    |> List.map (fun (name, unit) -> unit.Simplify(), name)
    |> List.distinctBy fst
    |> dict

/// A parsed unit as the library's display basis: the magnitude of one unit, its dimension, and
/// its notation. Preserve established labels, then use the canonical known alias.
/// Only unrecognized scales keep an explicit multiplier. Expects a simplified UnitExpr.
let rec unitExprToBasis (unitExpr: UnitExpr) : Units.UnitDisplayBasis =
    match unitExpr with
    | UnitExpr.BasicUnit u ->
        let v = basicUnitTypeToUnit u
        { Units.UnitDisplayBasis.Scale = v.Quantity
          Dimension = v.Unit
          Notation = Units.UnitDisplay.Named(string u) }
    | UnitExpr.Scale(n, inner) ->
        let b = unitExprToBasis inner
        let name =
            match scaledUnitLookUp.TryGetValue unitExpr, inner with
            | (true, label), _ -> Some label
            | _, UnitExpr.BasicUnit u when n = 1000Q -> Some("k" + string u)
            | _, UnitExpr.BasicUnit u when n = 1 / 100Q -> Some("c" + string u)
            | _, UnitExpr.BasicUnit u when n = 1 / 1000Q -> Some("m" + string u)
            | _ ->
                match knownUnitLabels.TryGetValue unitExpr with
                | true, label -> Some label
                | _ -> None
        { b with
            Scale = n * b.Scale
            Notation =
                match name with
                | Some label -> Units.UnitDisplay.Named label
                | None -> Units.UnitDisplay.scaled n b.Notation }
    | UnitExpr.Multiply(a, b) -> Units.UnitDisplayBasis.mul (unitExprToBasis a) (unitExprToBasis b)
    | UnitExpr.Divide(a, b) -> Units.UnitDisplayBasis.div (unitExprToBasis a) (unitExprToBasis b)
    | UnitExpr.Power(u, n) -> Units.UnitDisplayBasis.pow (unitExprToBasis u) n

/// The requested unit's label in the current format, without converting it or attaching a quantity.
let unitLabel (unitExpr: UnitExpr) =
    Units.UnitDisplay.format (expressionFormat = LatexFormat) (unitExprToBasis (unitExpr.Simplify())).Notation

let toCompoundUnits (targetUnitExprs: UnitExpr list) (x: Units.Units) : (Expression * string) list =
    let rec iterate x converted = function
        | [] -> List.rev converted
        | unitExpr:UnitExpr::rest ->
            let targetUnit : Units.Units = unitExprToUnits (unitExpr.Simplify())
            let label = unitLabel unitExpr

            printfn "%A" targetUnit
            printfn "%A" label 

            // Calculate how many of this unit fit
            let qty = Units.tounits targetUnit x
            printfn "%A" qty
            if List.isEmpty rest then List.rev ((qty, label)::converted)
            else
                match Expression.toRational qty with
                | Some qtyRat ->
                    // Get the integer part (major component)
                    let majorQty = BigRational.FromBigInt (BigRational.floor qtyRat)
                    let remainder = Expression.FromRational (qtyRat - majorQty) * targetUnit

                    iterate remainder ((Expression.FromRational majorQty, label)::converted) rest
                | None ->
                    match qty with
                    | Approximation (Real r) ->
                        let majorQty = Math.Floor r
                        let remainder = ofFloat (r - majorQty) * targetUnit
                        iterate remainder ((ofFloat majorQty, label)::converted) rest
                    | _ -> []

    iterate x [] targetUnitExprs

/// Replaces unbound unit variables with dimensionless symbols, so `a kg` can be printed.
/// Only used for display: evaluated results keep their Var nodes for solving.
let rec freeVarsAsSymbols =
    function
    | Units.UnitsExpr.Var v -> Units.UnitsExpr.Const(Expression.Symbol v)
    | Units.UnitsExpr.Add(a, b) -> Units.UnitsExpr.Add(freeVarsAsSymbols a, freeVarsAsSymbols b)
    | Units.UnitsExpr.Mul(a, b) -> Units.UnitsExpr.Mul(freeVarsAsSymbols a, freeVarsAsSymbols b)
    | Units.UnitsExpr.Div(a, b) -> Units.UnitsExpr.Div(freeVarsAsSymbols a, freeVarsAsSymbols b)
    | Units.UnitsExpr.Pow(a, b) -> Units.UnitsExpr.Pow(freeVarsAsSymbols a, freeVarsAsSymbols b)
    | Units.UnitsExpr.Neg a -> Units.UnitsExpr.Neg(freeVarsAsSymbols a)
    | Units.UnitsExpr.ForcedUnit(a, u) -> Units.UnitsExpr.ForcedUnit(freeVarsAsSymbols a, u)
    | e -> e

let evalForDisplay u = Units.UnitsExpr.eval [] (freeVarsAsSymbols u)

type ExpressionChoice =
    | NoExpression
    | UnitExpression of Units.UnitsExpr
    | ForcedUnitExpression of Units.UnitsExpr * UnitExpr
    | ForcedUnitCompoundExpr of Units.UnitsExpr * UnitExpr list
    | PureExpression of MathNet.Symbolics.Expression
    | EquationExpression of Equations.Equation
    | EquationListExpression of Equations.Equation list
    | String of string

    member this.PrettyPrint() =
        let prettifyCompoundUnits (values: (Expression * string) list) : string =
            values
            |> List.filter (fun (qty, _) ->          
                match qty with
                | Expression.Number n when n <> 0N -> true
                | Approximation (Real r) when abs r > 1e-10 -> true
                | _ -> false)
            |> List.map (fun (qty, unitStr) ->
                let qtyStr = 
                    match qty with
                    | Expression.Number n when n.IsInteger ->
                        let i = BigRational.ToBigInt n
                        i.ToString()
                    | Expression.Number _ -> fmt (Rational.round(qty, 3))
                    | Approximation (Real r) -> r.ToString("0.###", Globalization.CultureInfo.InvariantCulture)
                    | _ -> fmt qty
                sprintf "%s %s" qtyStr unitStr)
            |> String.concat ", "
            
        // Explicit conversions show decimals; the physical coefficient stays exact.
        let conversionCoefficient q =
            match q with
            | Expression.Number n when n.IsInteger -> q, fmt q
            | _ -> Units.UnitDisplay.roundedCoefficient 4 q
        let conversionText q = snd (conversionCoefficient q)
        let basicUnitToPhysicsTerm = UnitExpr.BasicUnit >> physicsTerm

        match this with
        | NoExpression -> ""
        | UnitExpression u -> evalForDisplay u |> Units.simplifyUnitDesc
        | EquationListExpression [eq]
        | EquationExpression eq -> $"{eq.ToString()}"
        | EquationListExpression eql -> 
            eql
            |> List.map (fun eq -> eq.ToString())
            |> String.concat "\n"

        | ForcedUnitCompoundExpr(unitexpr, tounitexprs) -> 
            let e = evalForDisplay unitexpr 
            let results = toCompoundUnits tounitexprs e   
            // Format as "X unit1, Y unit2, Z unit3" 
            let formatted = prettifyCompoundUnits results  
            if formatted = "" then "0"
            else formatted
        | ForcedUnitExpression(unitexpr, tounitexpr) ->
            let e = evalForDisplay unitexpr
            let asUnit = unitExprToUnits (tounitexpr.Simplify()) 
            match Units.toUnitQuantity asUnit e, tounitexpr with
            | Some q, UnitExpr.BasicUnit USD ->
                let qf = Expression.forceToFloat q
                let qfstr =  
                    if absf qf <= 0.01 then Prelude.Math.significantFiguresStr 2 qf 
                    else qf.ToString("N2", Globalization.CultureInfo.InvariantCulture)
                "$" + qfstr 
            | Some q, UnitExpr.BasicUnit u -> $"{conversionText q} {u}{basicUnitToPhysicsTerm u}"
            | Some q, (UnitExpr.Scale(_, UnitExpr.BasicUnit USD) as currscale) -> 
                let qfstr = 
                    let qf = Expression.forceToFloat q 
                    if absf qf <= 0.01 then Prelude.Math.significantFiguresStr 2 qf 
                    else qf.ToString("N2", Globalization.CultureInfo.InvariantCulture)
                let currlbl = 
                    match scaledUnitLookUp.TryGetValue currscale with
                    | true, lbl -> lbl
                    | false, _ -> "usd" 
                $"""{currencyCodeToSymbol currlbl}{qfstr}"""
            | Some q, UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1 / 100Q ->
                $"{conversionText q} c{u}{basicUnitToPhysicsTerm u}"
            | Some q, UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1000Q ->
                $"{conversionText q} k{u}{basicUnitToPhysicsTerm u}"
            | Some q, UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1 / 1000Q ->
                $"{conversionText q} m{u}{basicUnitToPhysicsTerm u}"
            | Some q, UnitExpr.Scale(n, UnitExpr.BasicUnit Ft) when n = 1 / 12Q -> $"{conversionText q} in (length)"
            | Some _, _ ->
                // The coefficient counts units of the requested basis, and that basis is what prints.
                let basis = unitExprToBasis (tounitexpr.Simplify())
                let coefficient = Units.UnitDisplayBasis.coefficient basis e.Quantity
                Units.UnitDisplay.formatQuantity conversionCoefficient coefficient basis.Notation
            | _ -> "invalid unit conversion"
        | PureExpression e -> fmt e
        | String s -> s

    static member PrettyPrint(e: ExpressionChoice) = e.PrettyPrint()


let rec substitute (env: Map<string, Expr>) (expr: Expr) : Expr =
    let sub = substitute env
    match expr with
    | Variable(Identifier(Symbol s)) ->
        match env.TryFind s with
        | Some v -> v
        | None -> expr
    | Number _ -> expr
    | DefineUnit _ -> expr

    | UnitExpr(e, u) -> UnitExpr(sub e, u)
    | ForcedUnitOutput(e, u) -> ForcedUnitOutput(sub e, u)
    | ForcedCompoundUnitOutput(e, us) -> ForcedCompoundUnitOutput(sub e, us)

    | Add(a, b) -> Add(sub a, sub b)
    | Subtract(a, b) -> Subtract(sub a, sub b)
    | Multiply(a, b) -> Multiply(sub a, sub b)
    | Divide(a, b) -> Divide(sub a, sub b)
    | Power(a, b) -> Power(sub a, sub b)

    | FunctionCall(name, args) -> FunctionCall(name, List.map sub args)
    | Simplify(level, body) -> Simplify(level, sub body)
    | Log(b, a) -> Log(sub b, sub a)
    | FormatFloat e -> FormatFloat(sub e)
    | FormatToEnglish(e, n) -> FormatToEnglish(sub e, n)

    | Equation(l, r) -> Equation(sub l, sub r)
    | SolveFor(t, e) -> SolveFor(sub t, sub e)
    | Differential(a, b) -> Differential(sub a, sub b)

    | DefineFunction(name, ps, body) -> DefineFunction(name, ps, body)
    | UserFunctionCall(name, args) -> UserFunctionCall(name, List.map sub args)
    | Assign(name, body) -> Assign(name, sub body)

/// The names an expression's value can depend on: its free variables, plus those in the
/// bodies of the user functions it calls (minus their parameters).
let dependencies (funs: string -> (string list * Expr) option) (expr: Expr) : Set<string> =
    let visitedFuns = Hashset<string>(StringComparer.OrdinalIgnoreCase)
    let rec go bound expr =
        let go' = go bound
        match expr with
        | Variable(Identifier(Symbol s)) -> if Set.contains s bound then Set.empty else Set.singleton s
        | Variable _ | Number _ | DefineUnit _ -> Set.empty
        | UnitExpr(e, _) | ForcedUnitOutput(e, _) | ForcedCompoundUnitOutput(e, _)
        | FormatFloat e | FormatToEnglish(e, _) | Simplify(_, e) -> go' e
        | Add(a, b) | Subtract(a, b) | Multiply(a, b) | Divide(a, b) | Power(a, b)
        | Log(a, b) | Equation(a, b) | SolveFor(a, b) -> Set.union (go' a) (go' b)
        | Differential(Variable(Identifier(Symbol name)), body) -> go (Set.add name bound) body
        | Differential(_, body) -> go' body
        | FunctionCall(_, args) -> Set.unionMany (List.map go' args)
        | UserFunctionCall(name, args) ->
            let fromArgs = Set.unionMany (List.map go' args)
            match funs name with
            | Some(ps, body) when visitedFuns.Add name -> Set.union fromArgs (go (Set.ofList ps) body)
            | _ -> fromArgs
        | DefineFunction(_, ps, body) -> go (Set.ofList ps) body
        | Assign(_, body) -> go' body
    go Set.empty expr

/// `name <- body` is refused when following body's names through the existing bindings leads
/// back to `name`. Gives the path, e.g. ["x"; "y"; "x"], when it does.
let findCycle (env: Env) (name: string) (body: Expr) : string list option =
    let vars = env.CurrentVars
    let deps e = dependencies env.CurrentFun e
    let rec search path visited current =
        if String.Equals(current, name, StringComparison.Ordinal) then Some(List.rev (current :: path))
        elif Set.contains current visited then None
        else
            match HashMap.tryFind current vars with
            | None -> None
            | Some e -> deps e |> Seq.tryPick (search (current :: path) (Set.add current visited))
    deps body |> Seq.tryPick (search [ name ] Set.empty)


let rec evalUnitExpr (scope: Scope) =
    let evalUnitExpr e = evalUnitExpr scope e
    function
    | Number n -> Units.UnitsExpr.Const n
    | UnitExpr(Number(Expression.Number _ as n), unit) -> Units.UnitsExpr.Val(n * unitExprToUnits unit)
    | UnitExpr(expr, unit) -> Units.UnitsExpr.Mul(evalUnitExpr expr, unitExprToSymbolicUnits unit)
    | Add(a, b) -> Units.UnitsExpr.Add(evalUnitExpr a, evalUnitExpr b)
    | Subtract(a, b) -> Units.UnitsExpr.Add(evalUnitExpr a, -evalUnitExpr b)
    | Multiply(a, b) -> Units.UnitsExpr.Mul(evalUnitExpr a, evalUnitExpr b)
    | Divide(a, b) -> Units.UnitsExpr.Div(evalUnitExpr a, evalUnitExpr b)
    | Power(a, b) -> Units.UnitsExpr.Pow(evalUnitExpr a, evalUnitExpr b)
    | Variable(Identifier(Symbol s)) when (scope.Var s).IsSome -> evalUnitExpr (scope.Var s).Value
    | Variable(Identifier(Symbol s)) when knownUnits.ContainsKey s -> unitExprToSymbolicUnits knownUnits.[s]
    | Variable(Identifier(Symbol s)) when scope.IsCustomUnit s -> Units.UnitsExpr.Val(Units.Units(s))
    | Variable(Identifier(Symbol s)) -> Units.UnitsExpr.Var s
    | Variable v -> Units.UnitsExpr.Const v
    | Simplify(level, body) ->
        let value = evalUnitExpr body |> evalUnitValue
        if value.Unit = 1Q then Units.UnitsExpr.Const(value.Quantity.simplify(level))
        else failwith "simplify: unit-bearing arguments are not supported"
    | UserFunctionCall(name, args) ->
        match scope.Fun name with
        | Some(ps, body) ->
            let argc = List.length args
            let arity = List.length ps
            if arity <> argc then
                failwithf "Arity mismatch: %s expects %d args, got %d" name arity argc
            else
                let env = List.zip ps args |> Map.ofList
                evalUnitExpr (substitute env body)
        | None ->
            failwithf "Unknown function: %s" name
    | FormatFloat _ | FormatToEnglish _ ->
        failwith "format not valid in unit expression context"
    | _ -> failwith "invalid unit expression"

let rec evalExpr (scope: Scope) e =
    let opfun op a b =
        match (a, b) with
        | Some a', Some b' -> Some(op a' b')
        | _ -> None

    let rec eval =
        function 
        | Number n -> Some n
        | UnitExpr _ -> None
        | Add(a, b) -> opfun (+) (eval a) (eval b)
        | Subtract(a, b) -> opfun (-) (eval a) (eval b)
        | Multiply(a, b) -> opfun (*) (eval a) (eval b)
        | Divide(a, b) -> opfun (/) (eval a) (eval b)
        | Power(a, b) -> opfun (fun a b -> a ** b) (eval a) (eval b)
        | Variable(Identifier(Symbol s)) when (scope.Var s).IsSome -> eval (scope.Var s).Value
        | Variable v -> Some v
        | Differential(Variable(Identifier(Symbol name) as variable), body) ->
            let symbolicScope =
                { scope with Var = fun s -> if s = name then None else scope.Var s }
            evalExpr symbolicScope body |> Option.map (diff variable)
        | Differential _ -> failwith "Differentiation requires a symbolic variable; differentiate before substituting a numeric argument."
        | Log(base_, arg) -> Option.map2 (fun b a -> Expression.Log(b, a)) (eval base_) (eval arg)
        | Simplify(level, body) -> eval body |> Option.map (fun value -> value.simplify(level))
        | FunctionCall(f, args) ->
            let values = List.map eval args
            if List.forall Option.isSome values then Some(applyBuiltin f (List.map Option.get values))
            else None
        | UserFunctionCall(name, args) ->
            match scope.Fun name with
            | Some(ps, body) when List.length ps = List.length args ->
                let env = List.zip ps args |> Map.ofList
                eval (substitute env body)
            | _ ->
                None
        | FormatFloat e ->
            Option.map (fun e -> Rational.round(e, sigDigits = 6)) (eval e)
        | _ -> None 
    eval e

let rec evalStatement (scope: Scope) =
    let evalStatement e = evalStatement scope e
    let evalExpr = evalExpr scope
    let evalUnitExpr e = evalUnitExpr scope e
    function
    | DefineFunction(name, _, _) -> String(sprintf "%s can only be defined at the start of a line" name)
    | Assign(name, _) -> String(sprintf "%s can only be assigned at the start of a line" name)

    | UserFunctionCall(name, args) ->
        match scope.Fun name with
        | Some(ps, body) ->
            if List.length ps <> List.length args then
                String(sprintf "Arity mismatch: %s expects %d args, got %d" name (List.length ps) (List.length args))
            else
                let env = List.zip ps args |> Map.ofList
                evalStatement (substitute env body)
        | None ->
            String(sprintf "Unknown function: %s" name)

    | DefineUnit _ -> NoExpression
    | ForcedUnitOutput(e, u) -> ForcedUnitExpression(evalUnitExpr e, u)
    | ForcedCompoundUnitOutput(e, us) -> ForcedUnitCompoundExpr(evalUnitExpr e, us)
    | FormatFloat _ as e ->
        match evalExpr e with
        | Some v -> PureExpression v
        | None -> PureExpression (Expression.Symbol ("Could not format as float."))
    | FormatToEnglish(e, precisionOpt) ->
        match evalExpr e with
        | Some expr ->
            let p = defaultArg precisionOpt 0
            String(Rational.toEnglish p expr)
        | None -> String "Could not format to English."
    | Equation(l,r) ->
        match evalExpr l, evalExpr r with
        | Some l', Some r' -> EquationExpression(Equations.Equation(l', r'))
        | _ -> String "Error evaluating equation."
    | SolveFor(t,Equation(eql,eqr)) ->
        match (evalExpr t, evalExpr eql, evalExpr eqr) with
        | Some t, Some l, Some r ->
            EquationListExpression (Solving.solveFor t (Equations.Equation(l, r)))
        | _ -> String "Error solving equation."
    | e ->
        match evalExpr e with
        | Some e -> PureExpression e
        | None -> UnitExpression(evalUnitExpr e)

/// Lookups for one computation. Reading the maps through the token registers them as
/// dependencies of the adaptive value being computed, so it re-runs when they change.
let private scopeOf (env: Env) (token: AdaptiveToken) : Scope =
    { Var = fun name -> (env.Var name).GetValue token
      Fun = fun name -> (env.Fun name).GetValue token
      IsCustomUnit = fun name -> (env.IsCustomUnit name).GetValue token }

/// The custom units a line introduces: `defunit:widget`, and every `Custom` unit in it, which
/// the parser accepted because it followed a number (`2 widgets`).
let customUnitsIn (expr: Expr) : Set<string> =
    let rec ofUnit =
        function
        | UnitExpr.BasicUnit(Custom s) -> Set.singleton s
        | UnitExpr.BasicUnit _ -> Set.empty
        | UnitExpr.Multiply(a, b) | UnitExpr.Divide(a, b) -> Set.union (ofUnit a) (ofUnit b)
        | UnitExpr.Power(u, _) | UnitExpr.Scale(_, u) -> ofUnit u
    let rec go =
        function
        | DefineUnit s -> Set.singleton s
        | UnitExpr(e, u) | ForcedUnitOutput(e, u) -> Set.union (go e) (ofUnit u)
        | ForcedCompoundUnitOutput(e, us) -> Set.union (go e) (Set.unionMany (List.map ofUnit us))
        | Number _ | Variable _ -> Set.empty
        | FormatFloat e | FormatToEnglish(e, _) | DefineFunction(_, _, e) | Assign(_, e) | Simplify(_, e) -> go e
        | Add(a, b) | Subtract(a, b) | Multiply(a, b) | Divide(a, b) | Power(a, b)
        | Log(a, b) | Equation(a, b) | SolveFor(a, b) | Differential(a, b) -> Set.union (go a) (go b)
        | FunctionCall(_, args) | UserFunctionCall(_, args) -> Set.unionMany (List.map go args)
    go expr

/// Evaluates a parsed line against `env`. Definitions, assignments and custom units update
/// `env` at once; every other line, and the value shown for an assignment, is a live result
/// that changes when a binding it read changes. Errors raised with failwith, such as a built-in
/// called with the wrong number of arguments, come back as a String result instead of an
/// exception.
let evalLive (env: Env) (e: Expr) : aval<ExpressionChoice> =
    let live e =
        AVal.custom (fun token ->
            try evalStatement (scopeOf env token) e
            with Microsoft.FSharp.Core.Operators.Failure msg -> String msg)
    env.AddCustomUnits(customUnitsIn e)
    match e with
    | DefineFunction(name, ps, body) ->
        env.Define(name, ps, body)
        AVal.constant (String(sprintf "defined %s/%d" name ps.Length))
    | Assign(name, body) ->
        match findCycle env name body with
        | Some path -> AVal.constant (String(sprintf "%s would be circular: %s" name (String.concat " -> " path)))
        | None ->
            env.Assign(name, body)
            live (Variable(Expression.Symbol name))
    | e -> live e

/// One-shot evaluation for a REPL or the tests below: the live result, forced once.
let eval e = evalLive env e |> AVal.force


parse "1000 m^3 : L" |> eval |> ExpressionChoice.PrettyPrint
parse "5 m^3 * 3 kg * 2"
parse "5^3 * 2"
parse "a^2 + b^2 + c^2"
parse "5kg*m/s^2 * 3"
parse "expand(a + b^2)"
parse "factor(354)" |> eval |> ExpressionChoice.PrettyPrint
parse "simplify(5 + 3 * 2)"
parse "sqrt(9)"
parse "16 * 6 s" |> eval |> ExpressionChoice.PrettyPrint
parse "150 kg : lb" |> eval |> ExpressionChoice.PrettyPrint
parse "5 + 3"
parse "5^(3 + 2) * 2 + 3"
parse "2 bits"
parse "2.61 billion kg"
parse "2.6 billion - 2" |> eval |> ExpressionChoice.PrettyPrint
parse "1.6e9 param * 32 bits/param" |> eval|> ExpressionChoice.PrettyPrint
parse "2.6 billion * 32" |> eval |> ExpressionChoice.PrettyPrint
parse "2.6 billion params * 32 bits/params"
|> eval
|> ExpressionChoice.PrettyPrint

parse "sin (0)" |> eval |> ExpressionChoice.PrettyPrint

// Derivatives stay unevaluated until eval(...) or a trailing ? is requested.
// ? applies to the whole arithmetic expression; use parentheses to delimit it.
parse "d/dx (x^3 + sin(x))" |> eval |> ExpressionChoice.PrettyPrint
parse "D(x^3 + sin(x), x)" |> eval |> ExpressionChoice.PrettyPrint
parse "d/dx (x^3 + sin(x))?" |> eval |> ExpressionChoice.PrettyPrint
parse "d/dy (x*y)?" |> eval |> ExpressionChoice.PrettyPrint
parse "eval(D(x^2, x))" |> eval |> ExpressionChoice.PrettyPrint
parse "simplify(D(x^2, x))" |> eval |> ExpressionChoice.PrettyPrint // keeps derivative notation

parse "fh(x, y) = x + y" |> eval |> ExpressionChoice.PrettyPrint
parse "fh(2, 3)" |> eval |> ExpressionChoice.PrettyPrint
parse "tok(d, p) = simplify(floor(300/31.0*d-p*300))"|> eval |> ExpressionChoice.PrettyPrint
parse "tok(23, 0.665)"|> eval |> ExpressionChoice.PrettyPrint
parse "floor(tok(23, 0.665))"|> eval |> ExpressionChoice.PrettyPrint
parse "simplify(floor(tok(23, 0.665)))"|> eval |> ExpressionChoice.PrettyPrint
parse "f(x, y) = x + y" |> eval |> ExpressionChoice.PrettyPrint
parse "f(2, 3)" |> eval |> ExpressionChoice.PrettyPrint
parse "f(2+3, 4)" |> eval |> ExpressionChoice.PrettyPrint
parse "f(cos(0), 4)"|> eval |> ExpressionChoice.PrettyPrint
parse "f(2)"|> eval |> ExpressionChoice.PrettyPrint // arity mismatch
parse "cos(x) = 1/2" |> eval |> ExpressionChoice.PrettyPrint // an equation: built-ins can't be redefined
parse "solve for x in f(x, 1) = 3" |> eval |> ExpressionChoice.PrettyPrint // an equation, not a definition

parse "gcd(12, 18, 30)" |> eval |> ExpressionChoice.PrettyPrint
parse "lcm(4, 6, 10)" |> eval |> ExpressionChoice.PrettyPrint
parse "gcd(12)" |> eval |> ExpressionChoice.PrettyPrint // too few arguments
parse "factor(360)" |> eval |> ExpressionChoice.PrettyPrint
parse "factor(2*x^2 - 2)" |> eval |> ExpressionChoice.PrettyPrint
parse "factor(x^2 + 1)" |> eval |> ExpressionChoice.PrettyPrint
parse "factor(x^2*y - y, x)" |> eval |> ExpressionChoice.PrettyPrint

parse "1.8 m : cm" |> eval |> ExpressionChoice.PrettyPrint
parse "1 kg : lb" |> eval |> ExpressionChoice.PrettyPrint
parse "1 m : ft" |> eval |> ExpressionChoice.PrettyPrint
parse "5 ft + 9 in : in" |> eval |> ExpressionChoice.PrettyPrint
parse "5 ft + 9 in : m" |> eval |> ExpressionChoice.PrettyPrint
parse "5 minutes / 2"
parse "cos (x + y^2)"
parse "(2 kilometer)"
parse "(2 km)"
parse "(2 kg)"
parse "(2 byte)"
parse "(2 bytes)"
parse "5m^3"
parse "log_e(c)"
parse "(5kg*m/s^2) * 3"
parse "(5 kg + 2kg) * 2"
parse "(5 meter + 2 m) + (1 km)"
parse "5 kg + 2kg * 2" |> eval |> ExpressionChoice.PrettyPrint
parse "5+1*2"
parse "5^3"
parse "a^2*b*c"
parse "a+2+c"
parse "a+b"
parse "a^b"
parse "a kg+b kg+c"
parse "a byte+b byte+c"
parse "a kg + b kg * c" |> eval // |> ExpressionChoice.PrettyPrint
parse "a byte + b byte * c"
parse "a + b"
parse "(2 megajoules)"
parse "2 gigabytes + 1 kilobytes" |> eval |> ExpressionChoice.PrettyPrint
parse "(80 kilobytes/s) : kilobits/s" |> eval |> ExpressionChoice.PrettyPrint
parse "3 meters/second" //|> eval |> ExpressionChoice.PrettyPrint

parse " "
parse ""
parse "300."
parse "exp(5) : float" |> eval |> ExpressionChoice.PrettyPrint
parse "round(exp(5))" |> eval |> ExpressionChoice.PrettyPrint
parse "round(exp(5), 3)" |> eval |> ExpressionChoice.PrettyPrint
parse "1003303332345 : eng" |> eval |> ExpressionChoice.PrettyPrint
parse "123_433_335 : eng 3" |> eval |> ExpressionChoice.PrettyPrint
parse "27^(1/3):float" |> eval 

parse "(60 + 40 + 95) * 1 minute"
 
parse "(60 + 40 + 95) * minutes"

parse "(60 + 40 + 95) minutes"
|> eval |> ExpressionChoice.PrettyPrint
    
parse "5*x = n" 
|> eval
|> ExpressionChoice.PrettyPrint

parse "solve for x in ln(2*x)-2 = n+5"
|> eval
|> ExpressionChoice.PrettyPrint

parse "-.13"
parse "1e9"
parse "2.3"
parse "30"
parse "-1_000_000"

parse "10 eur + 200 jpy : usd"
|> eval
|> ExpressionChoice.PrettyPrint

parse "solve for x in 2*x + 5 = 15" |> eval |> ExpressionChoice.PrettyPrint

parse "5 ft + 9 in : m" 
|> eval 
|> ExpressionChoice.PrettyPrint  

//TODO: fix unit display issue
parse "W/s"|> eval |> ExpressionChoice.PrettyPrint 
parse "(7.5 meter/second) : (kilometer/hour)"|> eval |> ExpressionChoice.PrettyPrint
parse "(7.5 m/s) : (km/hr)"|> eval |> ExpressionChoice.PrettyPrint

//TODO: check below
parse "(20 usd / year) : (usd / month)" 

parse "5 ft + 9 in : ft in" 
|> eval 
|> ExpressionChoice.PrettyPrint  

parse "1.7 m : ft in" 
|> eval 
|> ExpressionChoice.PrettyPrint  

parse "121312312 sec : yr month day" 
|> eval 
|> ExpressionChoice.PrettyPrint  



// Simple assertion helpers
let assertEqual name expected actual =
    if expected <> actual then
        failwithf "Assertion failed: %s. Expected: %A  Actual: %A" name expected actual
    else printfn "Assertion passed: %s" name

let assertTrue name cond =
    if not cond then failwithf "Assertion failed: %s" name
    else printfn "Assertion passed: %s" name

let inputNL = """
defunit:widget

2 widgets + 3 widget
(5 widget + 7 widgets) : widget
 
 """

let input = """defunit:widget
2 widgets + 3 widget
(5 widget + 7 widgets) : widget"""

let input2 = """5 + 3
6+1"""

mparse """20 chapters / 8 episodes"""
|> List.nth 0
|> eval
|> ExpressionChoice.PrettyPrint

let exprs = mparse input

let results = exprs |> List.map eval

match results with
| [ NoExpression
    ; UnitExpression uAdd
    ; ForcedUnitExpression (uForced, forcedUnitExpr) ] ->

    // Evaluate unit expressions
    let vAdd   = Units.UnitsExpr.eval [] uAdd        // should be 5 widget
    let vForced= Units.UnitsExpr.eval [] uForced     // internal sum 12 widget

    // Quantity checks (expect Expression.Number 5 and 12)
    assertEqual "Sum quantity (line 2)" (Expression.FromInteger 5I) vAdd.Quantity
    assertEqual "Forced sum quantity (line 3)" (Expression.FromInteger 12I) vForced.Quantity

    // Confirm the forced unit target is the custom unit 'widget'
    match forcedUnitExpr with
    | UnitExpr.BasicUnit (Custom name) ->
        assertEqual "Forced output target unit name" "widget" name
    | other -> failwithf "Unexpected forced unit expression: %A" other

    printfn "Custom unit multiline parse/eval test PASSED."
| other ->
    failwithf "Unexpected result shape: %A" other

// Tupled calls, built-ins, spaced unit operators, and printing unbound unit variables.
// Unit results are compared with the same input written without spaces rather than with a
// fixed string, so changes to the library's unit display don't break them.
let evalPrint (line: string) = parse line |> eval |> ExpressionChoice.PrettyPrint
let evalPrintOrError (line: string) = try evalPrint line with ex -> ex.Message
let parseFails (line: string) = try parse line |> ignore; false with _ -> true
let sameAs name spaced unspaced = assertEqual name (evalPrint unspaced) (evalPrint spaced)

// Built-ins: comma-separated arguments, argument counts checked
assertEqual "gcd of three" "6" (evalPrint "gcd(12, 18, 30)")
assertEqual "lcm of three" "60" (evalPrint "lcm(4, 6, 10)")
assertEqual "gcd with one argument" "gcd expects at least 2 arguments, got 1" (evalPrint "gcd(12)")
assertEqual "cos with two arguments" "cos expects 1 argument, got 2" (evalPrint "cos(1, 2)")
assertEqual "gcd of a non-integer" "Undefined" (evalPrint "gcd(1/2, 3)")
assertEqual "built-in names ignore case" "4" (evalPrint "GCD(8, 12)")
assertEqual "round to an integer" "148" (evalPrint "round(exp(5))")
assertEqual "round with three arguments" "round expects 1 to 2 arguments, got 3" (evalPrint "round(1, 2, 3)")
assertEqual "round with a symbolic precision" "round: the precision must be an integer, as in round(x, 3)" (evalPrint "round(2.345, x)")
assertEqual "factor an integer" "3²*2³*5" (evalPrint "factor(360)")
assertEqual "factor keeps the leading coefficient" "2*(x - 1)*(x + 1)" (evalPrint "factor(2*x^2 - 2)")
assertEqual "factor leaves x^2 + 1 whole" "x² + 1" (evalPrint "factor(x^2 + 1)")
assertEqual "factor with two variables and no variable named"
    "factor: the expression has more than one variable; name one, as in factor(p, x)" (evalPrint "factor(x*y + y)")
assertEqual "factor takes out a common symbolic factor" "y*(x + 1)*(x - 1)" (evalPrint "factor(x^2*y - y, x)")

// User functions: f(x, y) = ... and f(a, b)
assertEqual "define a function" "defined tadd/2" (evalPrint "tadd(x, y) = x + y")
assertEqual "call it" "5" (evalPrint "tadd(2, 3)")
assertEqual "expression arguments" "9" (evalPrint "tadd(2+3, 4)")
assertEqual "a call as an argument" "5" (evalPrint "tadd(cos(0), 4)")
assertEqual "too few arguments" "Arity mismatch: tadd expects 2 args, got 1" (evalPrint "tadd(2)")
assertEqual "define a one-argument function" "defined tsq/1" (evalPrint "tsq(x) = x^2")
assertEqual "nested calls" "16" (evalPrint "tsq(tsq(2))")
assertEqual "a call in an exponent" "16" (evalPrint "2^tsq(2)")
assertEqual "solve finds both roots of an even power"
    (set [ "x = 3"; "x = -3" ]) (set ((evalPrint "solve for x in tsq(x) = 9").Split('\n')))
assertEqual "unknown function inside an expression" "Unknown function: nosuch" (evalPrint "nosuch(2) + 1")
assertTrue "space-separated arguments no longer parse" (parseFails "tadd 2 3")
assertEqual "a built-in name on the left makes an equation" "cos(x) = 1/2" (evalPrint "cos(x) = 1/2")
assertEqual "inside solve, f(x) = ... is an equation" "x = 2" (evalPrint "solve for x in tadd(x, 1) = 3")
assertEqual "define a function that calls another" "defined tuse/1" (evalPrint "tuse(x) = tadd(x, x) * 2")
assertEqual "call it" "20" (evalPrint "tuse(5)")
evalPrint "tadd(x, y) = x - y" |> ignore
assertEqual "callers see a redefinition" "0" (evalPrint "tuse(5)")

// Units: spaces allowed around * and /; an operator not followed by a unit is arithmetic
sameAs "spaced unit operators" "5 kg * m / s^2" "5 kg*m/s^2"
sameAs "spaced output unit" "(80 kilobytes / s) : kilobits / s" "(80 kilobytes/s) : kilobits/s"
sameAs "spaces inside output unit parentheses" "(20 usd / year) : ( usd / month )" "(20 usd/year) : (usd/month)"
sameAs "a number after a unit is divided" "(1 + 2) m / 2" "1.5 m"
sameAs "number unit / number" "6 m / 2" "3 m"
sameAs "bare unit, space, operator" "m / 2" "0.5 m"
sameAs "bare unit plus a quantity" "kg + 1 kg" "2 kg"

// Unbound variables in unit results print as symbols
assertTrue "a kg prints" ((evalPrint "a kg").StartsWith "a kg")
assertTrue "a converted variable prints" ((evalPrint "x kg : g").StartsWith "1000*x g")
sameAs "variable times number" "a kg * 2" "2 * a kg"
assertTrue "a kg + b kg * c prints" ((evalPrint "a kg + b kg * c").Contains "kg")
assertTrue "adding a number to a mass is an error" ((evalPrintOrError "a kg + b kg + c").StartsWith "Units don't match")

// Assignment: x <- body stores the expression; results that read x are live.
assertEqual "assign shows the value" "3" (evalPrint "ta <- 3")
assertEqual "read a variable" "4" (evalPrint "ta + 1")
assertEqual "assign an expression in another variable" "7" (evalPrint "tb <- ta * 2 + 1")
assertEqual "an unbound name stays symbolic" "tz + 1" (evalPrint "tv <- tz + 1")
sameAs "variables in unit expressions" "ta * 2 m" "6 m"
assertEqual "variables pass through functions" "9" (evalPrint "tsq(ta)")
assertEqual "a parameter shadows a binding" "defined tsh/1" (evalPrint "tsh(ta) = ta + 1")
assertEqual "call with the shadowed name" "11" (evalPrint "tsh(10)")
assertEqual "= at the start of a line is still an equation" "tq = 5" (evalPrint "tq = 5")
assertEqual "self reference is a cycle" "ta would be circular: ta -> ta" (evalPrint "ta <- ta + 1")
assertEqual "indirect cycle" "ta would be circular: ta -> tb -> ta" (evalPrint "ta <- tb")
evalPrint "tf(x) = x + ta" |> ignore
evalPrint "tc <- tf(1)" |> ignore
assertEqual "a cycle through a function" "ta would be circular: ta -> tc -> ta" (evalPrint "ta <- tc")
assertEqual "the refused assignment left ta alone" "3" (evalPrint "ta")

// Live results: a result computed earlier changes when a binding it read changes.
let liveTb = parse "tb + 1" |> evalLive env
let liveTc = parse "tc" |> evalLive env
let liveTv = parse "tv" |> evalLive env
let show (v: aval<ExpressionChoice>) = AVal.force v |> ExpressionChoice.PrettyPrint
assertEqual "live result, before" "8" (show liveTb)
evalPrint "ta <- 10" |> ignore
assertEqual "live result after ta changes" "22" (show liveTb)
assertEqual "live result through a function" "11" (show liveTc)
evalPrint "tf(x) = x * ta" |> ignore
assertEqual "redefining a function updates live results" "10" (show liveTc)
assertEqual "a free name, before it is bound" "tz + 1" (show liveTv)
evalPrint "tz <- 5" |> ignore
assertEqual "binding a formerly free name updates live results" "6" (show liveTv)
printfn "Assignment tests PASSED."

// Custom units live in the env: one line's `2 things` makes `thing` a unit for later lines.
assertEqual "a number introduces a custom unit" "5 thing" (evalPrint "2 things + 3 thing")
assertEqual "the unit is known bare on the next line" "4 thing" (evalPrint "thing * 4")
assertEqual "function names ignore case" "9" (evalPrint "TSQ(3)")
printfn "Env tests PASSED."
assertTrue "a forced custom unit prints without a quantity label" ((evalPrint "(1 thing + 1 thing) : thing").StartsWith "2")
assertTrue "watts are power" ((evalPrint "5 W").EndsWith(" W (Power)", StringComparison.OrdinalIgnoreCase))
assertTrue "litres are volume" ((evalPrint "2 L").EndsWith(" L (Volume)", StringComparison.OrdinalIgnoreCase))
assertTrue "converted litres are volume" ((evalPrint "1000 m^3 : L").EndsWith " L (Volume)")
printfn "Physics term tests PASSED."

// D takes the expression first, matching the symbolic printer.
sameAs "D uses the printer's argument order" "D(x+y,x)" "d/dx (x+y)"
sameAs "D with two variables differentiates by the second" "D(x,y)" "d/dy x"
assertTrue "D rejects variable-first expressions" (parseFails "D(x,x+y)")
assertEqual "D evaluates with expression first" "1" (evalPrint "D(x+y,x)?")
sameAs "nested D matches Leibniz notation" "D(D(x*y^2,x),y)" "d/dy (d/dx (x*y^2))"
assertEqual "nested D evaluates" "2*y" (evalPrint "D(D(x*y^2,x),y)?")
let printedDerivative = evalPrint "d/dy (d/dx (x*y))"
assertEqual "printed derivatives parse back" printedDerivative (evalPrint printedDerivative)
// Requested units print through the library's display basis: one coefficient, counted in that unit.
assertEqual "7.5 m/s in km/hr" "27 km/hr" (evalPrint "(7.5 m/s) : (km/hr)")
sameAs "long spellings convert like short ones" "(7.5 meter/second) : (kilometer/hour)" "(7.5 m/s) : (km/hr)"
assertEqual "a mismatched conversion" "invalid unit conversion" (evalPrint "1 m : kg")
assertEqual "prefixed bytes retain their name" "2000 megabyte" (evalPrint "2 gigabytes : megabytes")
assertEqual "bits convert to prefixed bytes" "125000 kilobyte" (evalPrint "1 gigabit : kilobytes")
assertEqual "prefixed time retains its name" "180 kilominute" (evalPrint "3 kilohours : kilominutes")
assertEqual "mega on a basic unit retains its name" "5000 megawatt" (evalPrint "5 gigawatts : megawatt")
sameAs "giga symbol parses" "5 GW : megawatt" "5 gigawatts : megawatt"
sameAs "mega symbol parses" "5 MW : megawatt" "5 megawatts : megawatt"
assertEqual "GB means gigabytes" "1000 megabyte" (evalPrint "1 GB : megabytes")
assertEqual "MB means megabytes" "1000 megabyte" (evalPrint "1 gigabyte : MB")
assertEqual "bytes use their canonical name" "2000 byte" (evalPrint "2 kilobytes : bytes")
assertEqual "B uses the same canonical name" "2000 byte" (evalPrint "2 kB : B")
sameAs "B means bytes" "1 B : bits" "1 byte : bits"
sameAs "kB means kilobytes" "1 kB : bits" "1 kilobyte : bits"
sameAs "explicit bits remain bits" "1 gigabit : bits" "1000000000 bits : bits"
assertTrue "byte symbols are case sensitive" (parse "1 B" <> parse "1 b")
assertEqual "existing kilometre label" "2 km (Length)" (evalPrint "2 km : kilometer")
assertEqual "existing kilogram label" "3 kg (Mass)" (evalPrint "3000 g : kilogram")
assertEqual "prefixed label inside a quotient" "2000 megabyte/s" (evalPrint "2 gigabytes/s : megabytes/s")
assertEqual "an unknown scale retains its multiplier" "(7*m)"
    (unitLabel (UnitExpr.Scale(7Q, UnitExpr.BasicUnit M)))
assertTrue "a compound target keeps its prefix" ((evalPrint "2.5 km : km m").Contains " km, ")
printfn "Unit label tests PASSED."

// Rounding: round(x, n) is decimal places, `: float` is six significant digits
assertEqual "round to the nearest integer" "1764" (evalPrint "round(12345/7)")
assertEqual "round to two places" "1763.57" (evalPrint "round(12345/7, 2)")
assertEqual "round a third to two places" "0.33" (evalPrint "round(1/3, 2)")
assertEqual "round a midpoint away from zero" "2.35" (evalPrint "round(2.345, 2)")
assertEqual "round a negative midpoint away from zero" "-3" (evalPrint "round(-5/2)")
assertEqual "round zero" "0" (evalPrint "round(0)")
assertEqual "round a small float to an integer" "0" (evalPrint "round(0.04)")
assertEqual "round leaves an integer exact" "1267650600228229401496703205376" (evalPrint "round(2^100)")
assertEqual "round keeps symbols and exponents" "0.33*x³" (evalPrint "round(x^3/3, 2)")
assertEqual "a third as a float" "0.333333" (evalPrint "1/3 : float")
assertEqual "a root as a float" "1.41421" (evalPrint "sqrt(2) : float")
assertEqual "float noise is rounded off" "0.3" (evalPrint "0.1 + 0.2 : float")
assertEqual "zero as a float" "0" (evalPrint "0 : float")
assertEqual "a small float takes scientific form" "8.10045*10^(-5)" (evalPrint "1/12345 : float")
assertEqual "a large float takes scientific form" "1.26765*10^30" (evalPrint "2^100 : float")
assertEqual "a negative float in scientific form" "-8.10045*10^(-5)" (evalPrint "-1/12345 : float")
assertEqual "a symbolic coefficient as a float" "0.333333*x" (evalPrint "x/3 : float")
printfn "Rounding tests PASSED."

// A number takes the whole unit expression after it, powers included. The unit stops before arithmetic.
assertEqual "the power belongs to the unit" "1000000 L (Volume)" (evalPrint "1000 m^3 : L")
sameAs "a bracketed unit power" "1000 (m^3) : L" "1000 m^3 : L"
assertEqual "a bracketed quantity takes the power" "1000000000000 L (Volume)" (evalPrint "(1000 m)^3 : L")
assertEqual "a scaled number takes a unit power" "5000000000 L (Volume)" (evalPrint "5 million m^3 : L")
assertTrue "a unit stops before arithmetic" (
    match parse "5 m^3 * 3 kg * 2" with
    | Multiply(Multiply(UnitExpr(_, UnitExpr.Power(UnitExpr.BasicUnit M, 3)), UnitExpr(_, _)), Number _) -> true
    | _ -> false)
sameAs "a plural unit name" "2 meters" "2 m"
// Feet and inches are exact, so splitting a length has no float error.
assertEqual "feet and inches split exactly" "5 ft, 9 in" (evalPrint "5 ft + 9 in : ft in")
assertEqual "inches split into feet and inches" "5 ft, 9 in" (evalPrint "69 in : ft in")
printfn "Quantity parse tests PASSED."

// Conversion regressions: powers belong to units; rounding belongs only to display.
sameAs "plural units retain their powers" "2 meters^3 : L" "2 m^3 : L"
sameAs "a parenthesized unit takes a power" "1000 (m*s)^2" "1000 m^2*s^2"
assertTrue "unit powers preserve the coefficient" (
    match parse "1000 (m*s)^2" with
    | UnitExpr(Number(Expression.Number n), UnitExpr.Power(UnitExpr.Multiply(_, _), 2)) -> n = 1000N
    | _ -> false)
assertTrue "metres to feet display decimals" ((evalPrint "1 m : ft").StartsWith "3.281 ft")
assertTrue "minutes to hours display decimals" ((evalPrint "1 minute : hr").StartsWith "0.01667 hr")
assertTrue "grams to kilograms display decimals" ((evalPrint "7 g : kg").StartsWith "0.007 kg")
assertEqual "the last split unit retains its fraction" "5 ft, 6.929 in" (evalPrint "1.7 m : ft in")
let splitExactLength = toCompoundUnits [UnitExpr.BasicUnit Ft; UnitExpr.Scale(1Q/12Q, UnitExpr.BasicUnit Ft)] (17Q/10Q * Units.meter)
assertTrue "split components reconstruct the exact length" (
    match splitExactLength with
    | [feet, _; inches, _] ->
        (feet * Units.ft + inches * Units.inches).Quantity = (17Q/10Q * Units.meter).Quantity
        && inches = 880Q/127Q
    | _ -> false)
let splitOneUnit = toCompoundUnits [UnitExpr.BasicUnit Ft] (17Q/10Q * Units.meter)
assertTrue "a single split target keeps the full quantity" (
    match splitOneUnit with
    | [feet, _] -> feet * Units.ft.Quantity = (17Q/10Q * Units.meter).Quantity
    | _ -> false)
printfn "Conversion regression tests PASSED."
