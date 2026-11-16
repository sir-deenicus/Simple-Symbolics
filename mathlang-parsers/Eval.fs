module SimpleSymbolics.MathLang.Eval
open MathNet.Numerics
open Parser
open MathNet.Symbolics
open Prelude.Common
open MathNet.Symbolics.Core
open MathNet.Symbolics.Utils
open System
open FSharp.Data.Adaptive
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
    | UnitTypes.Flop -> Units.flop
    | UnitTypes.K -> Units.K
    | UnitTypes.A -> Units.amps
    | UnitTypes.Custom key -> Units.Units(key, key)
    | UnitTypes.UnavailableCurrency code -> failwithf "Exchange rate unavailable for %s" code
    | _ -> failwith "unit type not supported"

let rec unitExprToUnits =
    function
    | UnitExpr.BasicUnit u -> basicUnitTypeToUnit u
    | UnitExpr.Scale(multiplier, UnitExpr.BasicUnit u) -> basicUnitTypeToUnit u * multiplier
    | UnitExpr.Scale(multiplier, u) -> unitExprToUnits u * multiplier
    | UnitExpr.Multiply(u1, u2) -> unitExprToUnits u1 * unitExprToUnits u2
    | UnitExpr.Divide(u1, u2) -> unitExprToUnits u1 / unitExprToUnits u2
    | UnitExpr.Power(u, n) -> unitExprToUnits u ** n

let private physicsKinds =
    [ Units.meter.Unit, Length
      Units.sec.Unit, Time
      Units.gram.Unit, Mass
      Units.liter.Unit, Volume
      Units.N.Unit, Force
      Units.J.Unit, Energy
      Units.W.Unit, PhysicsUnits.Power
      Units.bits.Unit, Information
      Units.usd.Unit, Currency
      Units.unitless.Unit, PhysicsUnits.Unitless
      Units.flop.Unit, Computation
      Units.flops.Unit, ComputationRate
      Units.K.Unit, Temperature
      Units.amps.Unit, ElectricCurrent
      Units.C.Unit, Charge
      Units.volt.Unit, Voltage ] |> dict

let unitTypesToPhysicsUnits unit =
    let dimension = (unitExprToUnits unit).Unit
    match physicsKinds.TryGetValue dimension with
    | true, kind -> Some kind
    | false, _ -> None

/// " (Length)" after a quantity, or nothing for a unit with no known quantity.
let physicsTerm u =
    match unitTypesToPhysicsUnits u with
    | Some p -> $" ({p})"
    | None -> ""

let currencyCodeToSymbol = function 
    | "usd" -> "$"
    | "eur" -> "€"
    | "gbp" -> "£"
    | "cny" -> "CN¥"
    | "jpy" -> "¥"
    | "ngn" -> "₦"
    | code -> code 

// The first spelling of each expression is its canonical conversion label.
let scaledUnitLookUp =
    allUnits
    |> List.map (fun (name, unit) -> unit.Simplify(), name)
    |> List.distinctBy fst
    |> Dict.ofSeq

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
            match inner with
            | UnitExpr.BasicUnit ((M | S | G | L | N | J | W) as u) when n = 1000Q -> Some("k" + string u)
            | UnitExpr.BasicUnit ((M | S | G | L | N | J | W) as u) when n = 1 / 100Q -> Some("c" + string u)
            | UnitExpr.BasicUnit ((M | S | G | L | N | J | W) as u) when n = 1 / 1000Q -> Some("m" + string u)
            | _ ->
                match scaledUnitLookUp.TryGetValue unitExpr with
                | true, label -> Some label
                | false, _ -> None

        { b with
            Scale = n * b.Scale
            Notation =
                match name with
                | Some label -> Units.UnitDisplay.Named label
                | None -> Units.UnitDisplay.scaled n b.Notation }
    | (UnitExpr.Multiply _ | UnitExpr.Divide _ | UnitExpr.Power _) when scaledUnitLookUp.ContainsKey unitExpr ->
        let v = unitExprToUnits unitExpr
        { Units.UnitDisplayBasis.Scale = v.Quantity
          Dimension = v.Unit
          Notation = Units.UnitDisplay.Named(scaledUnitLookUp.[unitExpr]) }
    | UnitExpr.Multiply(a, b) -> Units.UnitDisplayBasis.mul (unitExprToBasis a) (unitExprToBasis b)
    | UnitExpr.Divide(a, b) -> Units.UnitDisplayBasis.div (unitExprToBasis a) (unitExprToBasis b)
    | UnitExpr.Power(u, n) -> Units.UnitDisplayBasis.pow (unitExprToBasis u) n

/// The requested unit's label in the current format, without converting it or attaching a quantity.
let unitLabel (unitExpr: UnitExpr) =
    Units.UnitDisplay.format (expressionFormat = LatexFormat) (unitExprToBasis (unitExpr.Simplify())).Notation

/// One parsed unit, before applying a literal's coefficient. The value keeps the unit's complete
/// scale, and its display basis is the parsed label, such as km, so that errors name the unit as written.
let private unitLiteralValue (unit: UnitExpr) =
    let basis = unitExprToBasis (unit.Simplify())
    if Units.UnitDisplayBasis.isUsableScale basis.Scale then Units.Units.FromBasis basis
    else failwith "unit literal: the unit must have a nonzero finite numeric scale"

/// The count of target units in source. The target keeps its parsed form, so that an error names it as written.
let conversionCount (targetExpr: UnitExpr, target: Units.Units) (source: Units.Units) =
    match Units.toUnitQuantity target source with
    | Some count -> count
    | None -> failwithf "Cannot convert %s to %s" source.UnitLabel (unitLabel targetExpr)

/// Applies the internal exchange cost once before an explicit currency conversion.
let private applyCurrencyFriction (targets: Units.Units list) (source: Units.Units) =
    let differsFromSource (target: Units.Units) =
        match source.DisplayBasis with
        | Some basis -> Expression.simplify (target.Quantity / basis.Scale) <> 1Q
        | None -> true
    if source.Unit = Units.usd.Unit
       && (targets |> List.exists (fun target -> target.Unit = Units.usd.Unit && differsFromSource target)) then
        source * (49Q / 50Q)
    else source

/// Splits x across the target units in order. Each unit except the last takes the whole number
/// of that unit that fits, and the remainder passes on. The last unit takes the whole remaining
/// quantity, and so does a unit whose count cannot be floored, such as a symbolic count.
let toCompoundUnits (targets: (UnitExpr * Units.Units) list) (x: Units.Units) : (Expression * (UnitExpr * Units.Units)) list =
    let rec iterate x converted = function
        | [] -> List.rev converted
        | ((_, targetUnit) as target)::rest ->
            let qty = conversionCount target x
            let wholeAndFraction =
                if List.isEmpty rest then None
                else
                    match Expression.toRational qty, qty with
                    | Some q, _ ->
                        // Truncate toward zero, so every component carries the sign of q.
                        let whole = BigRational.FromBigInt (if q.IsNegative then -(BigRational.floor (-q)) else BigRational.floor q)
                        Some (Expression.FromRational whole, Expression.FromRational (q - whole))
                    | None, Approximation (Real r) ->
                        let whole = Math.Truncate r
                        Some (ofFloat whole, ofFloat (r - whole))
                    | None, _ -> None
            match wholeAndFraction with
            | Some (whole, fraction) -> iterate (fraction * targetUnit) ((whole, target)::converted) rest
            | None -> List.rev ((qty, target)::converted)

    iterate x [] targets

/// Replaces unbound unit variables with dimensionless symbols before preparing a calculator result.
/// The source evaluator keeps Var nodes for solving.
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

let evalUnitValue u = Units.UnitsExpr.eval [] (freeVarsAsSymbols u)

type ExpressionChoice =
    | NoExpression
    | UnitExpression of Units.Units
    | ForcedUnitExpression of Expression * UnitExpr * Units.Units
    | ForcedUnitCompoundExpr of (Expression * (UnitExpr * Units.Units)) list
    | PureExpression of MathNet.Symbolics.Expression
    | EquationExpression of Equations.Equation
    | EquationListExpression of Equations.Equation list
    | SolveResultExpression of Solving.ScalarDomain * Expression * Equations.Equation * Solving.SolveBranch list
    | String of string
    | EvaluationError of string

    member this.PrettyPrint() =
        let prettifyCompoundUnits (values: (Expression * (UnitExpr * Units.Units)) list) : string =
            let shown =
                values
                |> List.filter (fun (qty, _) ->
                    // Drop only components known to be zero; symbolic components stay.
                    match qty with
                    | Expression.Number n -> n <> 0N
                    | Approximation (Real r) -> abs r > 1e-10
                    | _ -> true)
            // One minus in front applies to the whole amount: the first shown component
            // keeps its sign and the later ones, which share it, print their magnitudes.
            let negative =
                match shown with
                | (Expression.Number n, _) :: _ -> n.IsNegative
                | (Approximation (Real r), _) :: _ -> r < 0.0
                | _ -> false
            let magnitude qty =
                match qty with
                | Expression.Number n when n.IsNegative -> Expression.Number(-n)
                | Approximation (Real r) when r < 0.0 -> Approximation (Real(-r))
                | _ -> qty
            shown
            |> List.mapi (fun i (qty, (unitExpr, _)) ->
                let qty = if negative && i > 0 then magnitude qty else qty
                let qtyStr = 
                    match qty with
                    | Expression.Number n when n.IsInteger ->
                        let i = BigRational.ToBigInt n
                        i.ToString()
                    | Expression.Number _ -> fmt (Rational.round(qty, 3))
                    | Approximation (Real r) -> r.ToString("0.###", Globalization.CultureInfo.InvariantCulture)
                    | _ -> fmt qty
                sprintf "%s %s" qtyStr (unitLabel unitExpr))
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
        | UnitExpression u -> Units.simplifyUnitDesc u
        | EquationListExpression [eq]
        | EquationExpression eq -> $"{eq.ToString()}"
        | EquationListExpression eql -> 
            eql
            |> List.map (fun eq -> eq.ToString())
            |> String.concat "\n"
        | SolveResultExpression(_, _, _, []) -> "No solutions."
        | SolveResultExpression(domain, target, equation, branches) ->
            let describe (branch: Solving.SolveBranch) =
                let answer =
                    match branch.Outcome with
                    | Solving.SolveOutcome.ExactRoot value -> string (Equations.Equation(target, value))
                    | Solving.SolveOutcome.ApproximateRoot value -> sprintf "%s ≈ %s" (fmt target) (fmt value)
                    | Solving.SolveOutcome.AllValues -> sprintf "All values of %s" (fmt target)
                    | Solving.SolveOutcome.Unresolved(residual, reason) ->
                        let diagnostic = sprintf "Unresolved: %O. %O" residual reason
                        match reason with
                        | Solving.UnresolvedReason.ComplexExponentialFamily
                        | Solving.UnresolvedReason.ComplexPreimage _ ->
                            // The printed equation can use syntax that the parser rejects, such as exp(-t).
                            sprintf "%s For real solutions, enter the same equation after \"solve for real %s in\"." diagnostic (fmt target)
                        | Solving.UnresolvedReason.Other _ -> diagnostic
                match branch.Conditions with
                | [] -> answer
                | conditions -> answer + " when " + (conditions |> List.map fmt |> String.concat " and ")
            branches |> List.map describe |> String.concat "\n"

        | ForcedUnitCompoundExpr results ->
            // Format as "X unit1, Y unit2, Z unit3" 
            let formatted = prettifyCompoundUnits results  
            if formatted = "" then "0"
            else formatted
        | ForcedUnitExpression(q, tounitexpr, _) ->
            let formatCurrency symbol =
                let qf = Expression.forceToFloat q
                let magnitude = absf qf
                let amount =
                    if magnitude <= 0.01 then Prelude.Math.significantFiguresStr 2 magnitude
                    else magnitude.ToString("N2", Globalization.CultureInfo.InvariantCulture)
                (if qf < 0.0 then "-" else "") + symbol + amount
            match tounitexpr with
            | UnitExpr.BasicUnit USD -> formatCurrency "$"
            | UnitExpr.BasicUnit u -> $"{conversionText q} {u}{basicUnitToPhysicsTerm u}"
            | UnitExpr.Scale(_, UnitExpr.BasicUnit USD) as currscale ->
                let currlbl =
                    match scaledUnitLookUp.TryGetValue currscale with
                    | true, lbl -> lbl
                    | false, _ -> "usd"
                formatCurrency (currencyCodeToSymbol currlbl)

            | UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1 / 100Q ->
                $"{conversionText q} c{u}{basicUnitToPhysicsTerm u}"
            | UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1000Q ->
                $"{conversionText q} k{u}{basicUnitToPhysicsTerm u}"
            | UnitExpr.Scale(n, UnitExpr.BasicUnit u) when n = 1 / 1000Q ->
                $"{conversionText q} m{u}{basicUnitToPhysicsTerm u}"
            | UnitExpr.Scale(n, UnitExpr.BasicUnit Ft) when n = 1 / 12Q -> $"{conversionText q} in (length)"
            | _ ->
                // The coefficient counts units of the requested basis, and that basis is what prints.
                let basis = unitExprToBasis (tounitexpr.Simplify())
                let coefficient = Units.moneyCoefficient basis.Dimension conversionCoefficient
                Units.UnitDisplay.formatQuantity coefficient q basis.Notation + physicsTerm tounitexpr
        | PureExpression e -> fmt e
        | String s | EvaluationError s -> s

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
    | SolveFor(domain, t, e) -> SolveFor(domain, sub t, sub e)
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
        | Log(a, b) | Equation(a, b) | SolveFor(_, a, b) -> Set.union (go' a) (go' b)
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
    | UnitExpr(Number(Expression.Number _ as n), unit) -> Units.UnitsExpr.Val(n * unitLiteralValue unit)
    | UnitExpr(expr, unit) -> Units.UnitsExpr.Mul(evalUnitExpr expr, Units.UnitsExpr.Val(unitLiteralValue unit))
    | Add(a, b) -> Units.UnitsExpr.Add(evalUnitExpr a, evalUnitExpr b)
    | Subtract(a, b) -> Units.UnitsExpr.Add(evalUnitExpr a, -evalUnitExpr b)
    | Multiply(a, b) -> Units.UnitsExpr.Mul(evalUnitExpr a, evalUnitExpr b)
    | Divide(a, b) -> Units.UnitsExpr.Div(evalUnitExpr a, evalUnitExpr b)
    | Power(a, b) -> Units.UnitsExpr.Pow(evalUnitExpr a, evalUnitExpr b)
    | Variable(Identifier(Symbol s)) when (scope.Var s).IsSome -> evalUnitExpr (scope.Var s).Value
    | Variable(Identifier(Symbol s)) when knownUnits.ContainsKey s -> Units.UnitsExpr.Val(unitLiteralValue knownUnits.[s])
    | Variable(Identifier(Symbol s)) when scope.IsCustomUnit s -> Units.UnitsExpr.Val(Units.Units(s))
    | Variable(Identifier(Symbol s)) -> Units.UnitsExpr.Var s
    | Variable v -> Units.UnitsExpr.Const v
    | Simplify(level, body) ->
        let value = evalUnitExpr body |> evalUnitValue
        if value.Unit = 1Q then Units.UnitsExpr.Const(value.Quantity.simplify(level))
        else failwith "simplify: unit-bearing arguments are not supported"
    | FunctionCall(name, args) ->
        validateBuiltinArity name (List.length args)
        let values = args |> List.map (evalUnitExpr >> evalUnitValue)
        match name.ToLowerInvariant(), values with
        | "round", [ value ] -> Units.UnitsExpr.Val(Units.Units.Round(0, value))
        | "round", [ value; precision ] ->
            match precision.Unit, Expression.simplify precision.Quantity with
            | dimension, Expression.Number n when dimension = 1Q && n.IsInteger && n >= 0N && n <= 15N ->
                Units.UnitsExpr.Val(Units.Units.Round(int n.Numerator, value))
            | _ -> failwith "round: the precision must be a dimensionless integer from 0 to 15"
        | "sqrt", [ value ] when value.Unit <> 1Q -> Units.UnitsExpr.Val(Units.Units.Sqrt value)
        | _, values when values |> List.forall (fun value -> value.Unit = 1Q) ->
            values |> List.map (fun value -> value.Quantity) |> applyBuiltin name |> Units.UnitsExpr.Const
        | _ -> failwithf "%s: unit-bearing arguments are not supported" name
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
    let evalWithScope = evalStatement
    let evalStatement e = evalStatement scope e
    let evalExpr = evalExpr scope
    let evalUnitExpr e = evalUnitExpr scope e
    function
    | DefineFunction(name, _, _) -> EvaluationError(sprintf "%s can only be defined at the start of a line" name)
    | Assign(name, _) -> EvaluationError(sprintf "%s can only be assigned at the start of a line" name)

    | UserFunctionCall(name, args) ->
        match scope.Fun name with
        | Some(ps, body) ->
            if List.length ps <> List.length args then
                EvaluationError(sprintf "Arity mismatch: %s expects %d args, got %d" name (List.length ps) (List.length args))
            else
                let env = List.zip ps args |> Map.ofList
                evalStatement (substitute env body)
        | None ->
            EvaluationError(sprintf "Unknown function: %s" name)

    | DefineUnit _ -> NoExpression
    | ForcedUnitOutput(e, u) ->
        let target = unitExprToUnits (u.Simplify())
        let value = evalUnitExpr e |> evalUnitValue |> applyCurrencyFriction [target]
        ForcedUnitExpression(conversionCount (u, target) value, u, target)
    | ForcedCompoundUnitOutput(e, us) ->
        let targets = us |> List.map (fun u -> u, unitExprToUnits (u.Simplify()))
        let value = evalUnitExpr e |> evalUnitValue |> applyCurrencyFriction (targets |> List.map snd)
        ForcedUnitCompoundExpr(toCompoundUnits targets value)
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
    | SolveFor(domain, Variable(Identifier(Symbol name) as target), Equation(eql, eqr)) ->
        let symbolicScope =
            { scope with Var = fun s -> if s = name then None else scope.Var s }
        match evalWithScope symbolicScope (Equation(eql, eqr)) with
        | EquationExpression equation ->
            match Solving.solveForChecked domain target equation with
            | Result.Ok branches -> SolveResultExpression(domain, target, equation, branches)
            | Result.Error message -> EvaluationError message
        | _ -> EvaluationError "Solving requires a scalar target and a scalar equation."
    | SolveFor _ -> EvaluationError "Solving requires a symbolic target and an equation."
    | e ->
        match evalExpr e with
        | Some e -> PureExpression e
        | None -> UnitExpression(evalUnitExpr e |> evalUnitValue)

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
        | Log(a, b) | Equation(a, b) | SolveFor(_, a, b) | Differential(a, b) -> Set.union (go a) (go b)
        | FunctionCall(_, args) | UserFunctionCall(_, args) -> Set.unionMany (List.map go args)
    go expr

/// Evaluates a parsed line against `env`. Definitions, assignments and custom units update
/// `env` at once; every other line, and the value shown for an assignment, is a live result
/// that changes when a binding it read changes. Errors raised with failwith, such as a built-in
/// called with the wrong number of arguments, come back as an EvaluationError instead of an
/// exception.
let evalLive (env: Env) (e: Expr) : aval<ExpressionChoice> =
    let live e =
        AVal.custom (fun token ->
            try evalStatement (scopeOf env token) e
            with Microsoft.FSharp.Core.Operators.Failure msg -> EvaluationError msg)
    env.AddCustomUnits(customUnitsIn e)
    match e with
    | DefineFunction(name, ps, body) ->
        env.Define(name, ps, body)
        AVal.constant (String(sprintf "defined %s/%d" name ps.Length))
    | Assign(name, body) ->
        match findCycle env name body with
        | Some path -> AVal.constant (EvaluationError(sprintf "%s would be circular: %s" name (String.concat " -> " path)))
        | None ->
            env.Assign(name, body)
            live (Variable(Expression.Symbol name))
    | e -> live e

/// One-shot evaluation for a REPL: the live result, forced once.
let eval (env: Env) e = evalLive env e |> AVal.force
