module SimpleSymbolics.MathLang.Eval
open MathNet.Numerics
open Parser
open MathNet.Symbolics
open Prelude.Common
open MathNet.Symbolics.Core
open MathNet.Symbolics.Utils
open System
open MathNet.Symbolics.NumberProperties
open SimpleSymbolics.MathLang.Types 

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
    | UnitTypes.Custom s ->
        seenCustomUnits.Add(depluralize s) |> ignore
        Units.Units(depluralize s, s)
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

let unitTypesToPhysicsUnits =
    function
    | UnitExpr.BasicUnit M -> Length
    | UnitExpr.BasicUnit S -> Time
    | UnitExpr.BasicUnit G -> Mass
    | UnitExpr.BasicUnit L -> Length
    | UnitExpr.BasicUnit LB -> Mass
    | UnitExpr.BasicUnit Ft -> Length
    | UnitExpr.BasicUnit N -> Force
    | UnitExpr.BasicUnit J -> Energy
    | UnitExpr.BasicUnit Bits -> Information
    | UnitExpr.Power(UnitExpr.BasicUnit M, 3) -> Volume
    | UnitExpr.BasicUnit USD -> Currency
    | UnitExpr.BasicUnit Unitless -> PhysicsUnits.Unitless
    | _ -> failwith "unit type not supported"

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
        UnitExpr.Scale(scale, UnitExpr.BasicUnit baseunit), lbl) 
    |> Dict.ofSeq

scaledUnitLookUp.MergeWith(konst, unitStringsLookUp)
     
let toCompoundUnits (targetUnitExprs: UnitExpr list) (x: Units.Units) : (Expression * string) list =
    let rec iterate x converted = function
        | [] -> List.rev converted
        | unitExpr:UnitExpr::rest ->
            let targetUnit : Units.Units = unitExprToUnits (unitExpr.Simplify()) 
            let label = 
                match scaledUnitLookUp.TryGetValue(unitExpr.Simplify()) with
                | true, lbl -> lbl
                | false, _ -> 
                    // Fallback: use the UnitExpr's string representation
                    match unitExpr with
                    | UnitExpr.BasicUnit ut -> ut.ToString()
                    | UnitExpr.Scale(_, UnitExpr.BasicUnit ut) -> ut.ToString()
                    | _ -> targetUnit.AltUnit
            
            printfn "%A" targetUnit
            printfn "%A" label 

            // Calculate how many of this unit fit
            let qty = Units.tounits targetUnit x
            printfn "%A" qty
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
            
        let prettifyUnits (u: Units.Units) =
            match u.Quantity with
            | Expression.Number n when n = 1N -> fmt u.Unit
            | Expression.Number n when n = 1000N -> $"kilo{fmt u.Unit}"
            | Expression.Number n when
                n.IsInteger
                && BigInteger.Remainder(BigRational.ToBigInt(n), 8I) = 0I
                && containsVar ! "bits" u.Unit
                ->
                let rep = replaceSymbolWith ! "bytes" ! "bits" u.Unit

                match pow10ToPrefix n with
                | None -> $"{Units.simplifyUnitDesc u}"
                | Some s -> $"{s}{fmt rep}"
            | _ -> $"{Units.simplifyUnitDesc u}"

        let basicUnitToPhysicsTerm = UnitExpr.BasicUnit >> unitTypesToPhysicsUnits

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
            | Some q, UnitExpr.BasicUnit u -> $"{fmt q} {u} ({unitTypesToPhysicsUnits (UnitExpr.BasicUnit u)})"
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
                $"{fmt q} c{u} ({basicUnitToPhysicsTerm u})"
            | Some q, UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1000Q ->
                $"{fmt q} k{u} ({basicUnitToPhysicsTerm u})"
            | Some q, UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1 / 1000Q ->
                $"{fmt q} m{u} ({basicUnitToPhysicsTerm u})"
            | Some q, UnitExpr.Scale(n, UnitExpr.BasicUnit Ft) when n = 1 / 12Q -> $"{fmt q} in (length)"
            | Some q, _ -> 
                $"{fmt (Rational.simplifyNumbers 4 q)} {prettifyUnits asUnit}"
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
    | Log(b, a) -> Log(sub b, sub a)
    | FormatFloat e -> FormatFloat(sub e)
    | FormatToEnglish(e, n) -> FormatToEnglish(sub e, n)

    | Equation(l, r) -> Equation(sub l, sub r)
    | SolveFor(t, e) -> SolveFor(sub t, sub e)
    | Differential(a, b) -> Differential(sub a, sub b)

    | DefineFunction(name, ps, body) -> DefineFunction(name, ps, body)
    | UserFunctionCall(name, args) -> UserFunctionCall(name, List.map sub args)


let rec evalUnitExpr =
    function 
    | Number n -> Units.UnitsExpr.Const n
    | UnitExpr(Number(Expression.Number _ as n), unit) -> Units.UnitsExpr.Val(n * unitExprToUnits unit)
    | UnitExpr(expr, unit) -> Units.UnitsExpr.Mul(evalUnitExpr expr, unitExprToSymbolicUnits unit)
    | Add(a, b) -> Units.UnitsExpr.Add(evalUnitExpr a, evalUnitExpr b)
    | Subtract(a, b) -> Units.UnitsExpr.Add(evalUnitExpr a, -evalUnitExpr b)
    | Multiply(a, b) -> Units.UnitsExpr.Mul(evalUnitExpr a, evalUnitExpr b)
    | Divide(a, b) -> Units.UnitsExpr.Div(evalUnitExpr a, evalUnitExpr b)
    | Power(a, b) -> Units.UnitsExpr.Pow(evalUnitExpr a, evalUnitExpr b)
    | Variable(Identifier(Symbol s)) when knownUnits.ContainsKey s -> unitExprToSymbolicUnits knownUnits.[s]
    | Variable(Identifier(Symbol s)) when seenCustomUnits.Contains s -> Units.UnitsExpr.Val(Units.Units(s))
    | Variable(Identifier(Symbol s)) -> Units.UnitsExpr.Var s
    | Variable v -> Units.UnitsExpr.Const v
    | UserFunctionCall(name, args) ->
        match userFunctions.TryGetValue(name) with
        | true, (ps, body) ->
            let argc = List.length args
            let arity = List.length ps
            if arity <> argc then
                failwithf "Arity mismatch: %s expects %d args, got %d" name arity argc
            else
                let env = List.zip ps args |> Map.ofList
                evalUnitExpr (substitute env body)
        | _ ->
            failwithf "Unknown function: %s" name
    | FormatFloat _ | FormatToEnglish _ ->
        failwith "format not valid in unit expression context"
    | _ -> failwith "invalid unit expression"

let evalExpr e =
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
        | Variable v -> Some v 
        | Log(base_, arg) -> Option.map2 (fun b a -> Expression.Log(b, a)) (eval base_) (eval arg)
        | FunctionCall(f, args) ->
            let values = List.map eval args
            if List.forall Option.isSome values then Some(applyBuiltin f (List.map Option.get values))
            else None
        | UserFunctionCall(name, args) ->
            match userFunctions.TryGetValue(name) with
            | true, (ps, body) when List.length ps = List.length args ->
                let env = List.zip ps args |> Map.ofList
                eval (substitute env body)
            | _ ->
                None
        | FormatFloat e ->
            Option.map (fun e -> Rational.round(e, sigDigits = 6)) (eval e)
        | _ -> None 
    eval e

let rec evalStatement =
    function
    | DefineFunction(name, ps, body) ->
        userFunctions.[name] <- (ps, body)
        String(sprintf "defined %s/%d" name ps.Length)

    | UserFunctionCall(name, args) ->
        match userFunctions.TryGetValue(name) with
        | true, (ps, body) ->
            if List.length ps <> List.length args then
                String(sprintf "Arity mismatch: %s expects %d args, got %d" name (List.length ps) (List.length args))
            else
                let env = List.zip ps args |> Map.ofList
                evalStatement (substitute env body)
        | _ ->
            String(sprintf "Unknown function: %s" name)
 
    | DefineUnit s ->
        seenCustomUnits.Add(depluralize s) |> ignore
        NoExpression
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

/// Evaluates a parsed line. Errors raised with failwith, such as a built-in called with the
/// wrong number of arguments, come back as a String result instead of an exception.
let eval e =
    try evalStatement e with Microsoft.FSharp.Core.Operators.Failure msg -> String msg
        