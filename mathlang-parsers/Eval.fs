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

let private prettifyCompoundUnits label (values: (Expression * (UnitExpr * Units.Units)) list) =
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
        sprintf "%s %s" qtyStr (label unitExpr))
    |> String.concat ", "

[<RequireQualifiedAccess>]
type TemporalValue =
    | Date of DateOnly
    | Time of TimeOnly
    | DateTime of DateTimeOffset

type ExpressionChoice =
    | NoExpression
    | UnitExpression of Units.Units
    | ForcedUnitExpression of Expression * UnitExpr * Units.Units
    | ForcedUnitCompoundExpr of (Expression * (UnitExpr * Units.Units)) list
    | PureExpression of MathNet.Symbolics.Expression
    | TemporalExpression of TemporalValue
    | EquationExpression of Equations.Equation
    | EquationListExpression of Equations.Equation list
    | SolveResultExpression of Solving.ScalarDomain * Expression * Equations.Equation * Solving.SolveBranch list
    | String of string
    | EvaluationError of string

    member this.PrettyPrint() =
        // Explicit conversions show decimals; the physical coefficient stays exact.
        let conversionCoefficient q =
            match q with
            | Expression.Number n when n.IsInteger -> q, fmt q
            | _ -> Units.UnitDisplay.roundedCoefficient 4 q
        let conversionText q = snd (conversionCoefficient q)
        let basicUnitToPhysicsTerm = UnitExpr.BasicUnit >> physicsTerm
        let culture = Globalization.CultureInfo.InvariantCulture
        let clockFormat seconds = if seconds = 0 then "HH:mm" else "HH:mm:ss"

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
            let formatted = prettifyCompoundUnits unitLabel results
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
        | TemporalExpression(TemporalValue.Date d) -> d.ToString("yyyy-MM-dd (dddd)", culture)
        | TemporalExpression(TemporalValue.Time t) -> t.ToString(clockFormat t.Second, culture)
        | TemporalExpression(TemporalValue.DateTime t) ->
            t.ToString("yyyy-MM-dd " + clockFormat t.Second + " (dddd)", culture)
        | String s | EvaluationError s -> s

    static member PrettyPrint(e: ExpressionChoice) = e.PrettyPrint()


// trace-impl: evaluator pending
let private notImplemented (expr: Expr) =
    let case =
        match expr with
        | Lambda _ -> "lambda"
        | Expr.List _ -> "list"
        | Trace _ -> "trace"
        | Recorded _ -> "recorded"
        | Hold _ -> "hold"
        | Open _ -> "open"
        | _ -> "call target"
    failwithf "not implemented: %s" case

let rec private mapLeaves replace expr =
    let sub = mapLeaves replace
    match expr with
    | Variable _ | Number _ | Temporal _ | CalendarMonths _ | DefineUnit _ -> replace expr

    | UnitExpr(e, u) -> UnitExpr(sub e, u)
    | ForcedUnitOutput(e, u) -> ForcedUnitOutput(sub e, u)
    | ForcedCompoundUnitOutput(e, us) -> ForcedCompoundUnitOutput(sub e, us)

    | Add(a, b) -> Add(sub a, sub b)
    | Subtract(a, b) -> Subtract(sub a, sub b)
    | Multiply(a, b) -> Multiply(sub a, sub b)
    | Divide(a, b) -> Divide(sub a, sub b)
    | Modulo(a, b) -> Modulo(sub a, sub b)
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
    // trace-impl: evaluator pending (the target is not mapped yet)
    | Call(target, args) -> Call(target, List.map sub args)
    | Assign(name, body) -> Assign(name, sub body)
    // trace-impl: evaluator pending
    | Lambda _ | Expr.List _ | Trace _ | Recorded _ | Hold _ | Open _ -> notImplemented expr

let substitute (env: Map<string, Expr>) =
    mapLeaves (function
        | Variable(Identifier(Symbol s)) as expr -> env.TryFind s |> Option.defaultValue expr
        | expr -> expr)

/// The names an expression's value can depend on: its free variables, plus those in the
/// bodies of the user functions it calls (minus their parameters).
let dependencies (funs: string -> (string list * Expr) option) (expr: Expr) : Set<string> =
    let visitedFuns = Hashset<string>(StringComparer.OrdinalIgnoreCase)
    let rec go bound expr =
        let go' = go bound
        match expr with
        | Variable(Identifier(Symbol s)) -> if Set.contains s bound then Set.empty else Set.singleton s
        | Variable _ | Number _ | Temporal _ | CalendarMonths _ | DefineUnit _ -> Set.empty
        | UnitExpr(e, _) | ForcedUnitOutput(e, _) | ForcedCompoundUnitOutput(e, _)
        | FormatFloat e | FormatToEnglish(e, _) | Simplify(_, e) -> go' e
        | Add(a, b) | Subtract(a, b) | Multiply(a, b) | Divide(a, b) | Modulo(a, b) | Power(a, b)
        | Log(a, b) | Equation(a, b) | SolveFor(_, a, b) -> Set.union (go' a) (go' b)
        | Differential(Variable(Identifier(Symbol name)), body) -> go (Set.add name bound) body
        | Differential(_, body) -> go' body
        | FunctionCall(_, args) -> Set.unionMany (List.map go' args)
        | Call(Variable(Identifier(Symbol name)), args) ->
            let fromArgs = Set.unionMany (List.map go' args)
            match funs name with
            | Some(ps, body) when visitedFuns.Add name -> Set.union fromArgs (go (Set.ofList ps) body)
            | _ -> fromArgs
        | DefineFunction(_, ps, body) -> go (Set.ofList ps) body
        | Assign(_, body) -> go' body
        // trace-impl: evaluator pending
        | Call _ | Lambda _ | Expr.List _ | Trace _ | Recorded _ | Hold _ | Open _ -> notImplemented expr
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


let private temporalRange action =
    try action ()
    with
    | :? ArgumentException
    | :? OverflowException -> failwith "Temporal result is out of range."

let private resolveDate (now: DateTimeOffset) = function
    | TemporalDate.Date date -> date
    | TemporalDate.Today -> DateOnly.FromDateTime now.DateTime
    | TemporalDate.Tomorrow -> temporalRange (fun () -> (DateOnly.FromDateTime now.DateTime).AddDays 1)
    | TemporalDate.MonthDay(month, day) ->
        if day > DateTime.DaysInMonth(now.Year, month) then
            failwithf "invalid date %04d-%02d-%02d" now.Year month day
        DateOnly(now.Year, month, day)

let private resolveLocal written (zone: TimeZoneInfo) (local: DateTime) =
    let invalid () =
        let stamp = local.ToString("yyyy-MM-dd HH:mm:ss", Globalization.CultureInfo.InvariantCulture)
        failwithf "invalid local time %s" stamp
    temporalRange (fun () ->
        let validLocal =
            if not (zone.IsInvalidTime local) then local
            elif written then invalid ()
            else
                let before = DateTime(max DateTime.MinValue.Ticks (local.Ticks - TimeSpan.TicksPerDay))
                let after = DateTime(min DateTime.MaxValue.Ticks (local.Ticks + TimeSpan.TicksPerDay))
                let gap = zone.GetUtcOffset after - zone.GetUtcOffset before
                if gap <= TimeSpan.Zero then invalid ()
                let shifted = local.Add gap
                if zone.IsInvalidTime shifted then invalid ()
                shifted
        let offset =
            if zone.IsAmbiguousTime validLocal then zone.GetAmbiguousTimeOffsets validLocal |> Array.max
            else zone.GetUtcOffset validLocal
        DateTimeOffset(validLocal, offset))

let private temporalLiteral (scope: Scope) = function
    | TemporalLiteral.Date date -> TemporalValue.Date(resolveDate scope.Now date)
    | TemporalLiteral.Time time -> TemporalValue.Time time
    | TemporalLiteral.DateTime(date, time) ->
        let day = resolveDate scope.Now date
        TemporalValue.DateTime(resolveLocal true scope.Zone (day.ToDateTime time))
    | TemporalLiteral.Now -> TemporalValue.DateTime scope.Now
    | TemporalLiteral.Instant instant -> TemporalValue.DateTime instant

let private captureRelativeWords now =
    let captureDate = function
        | (TemporalDate.Today | TemporalDate.Tomorrow) as relative -> TemporalDate.Date(resolveDate now relative)
        | date -> date
    mapLeaves (function
        | Temporal TemporalLiteral.Now -> Temporal(TemporalLiteral.Instant now)
        | Temporal(TemporalLiteral.Date date) -> Temporal(TemporalLiteral.Date(captureDate date))
        | Temporal(TemporalLiteral.DateTime(date, time)) -> Temporal(TemporalLiteral.DateTime(captureDate date, time))
        | expr -> expr)

type private DifferenceFormat = WholeDays | DayHourMinute

type private UnitEvaluation =
    | TemporalValue of TemporalValue
    | Difference of TimeSpan * DifferenceFormat
    | CalendarSpan of months: bigint * quantity: Units.Units
    | UnitValue of Units.UnitsExpr

let private duration (span: TimeSpan) =
    let ticks = Expression.FromInteger(bigint span.Ticks)
    Units.sec * (ticks / Expression.FromInteger(bigint TimeSpan.TicksPerSecond))

let private temporalKind = function
    | TemporalValue.Date _ -> "a date"
    | TemporalValue.Time _ -> "a clock time"
    | TemporalValue.DateTime _ -> "a date and time"

let private invalidModulo () = failwith "mod needs whole numbers and a positive modulus"

let private modulo a b =
    match a, b with
    | Expression.Number left, Expression.Number right when left.IsInteger && right.IsInteger && right > 0N ->
        let modulus = right.Numerator
        let remainder = left.Numerator % modulus
        Expression.FromInteger(if remainder < 0I then remainder + modulus else remainder)
    | _ -> invalidModulo ()

let private asUnitExpr operation = function
    | UnitValue expr -> expr
    | Difference(span, _) -> Units.UnitsExpr.Val(duration span)
    | CalendarSpan(_, quantity) -> Units.UnitsExpr.Val quantity
    | TemporalValue _ when operation = "mod" -> invalidModulo ()
    | TemporalValue value -> failwithf "%s cannot use %s." operation (temporalKind value)

let private durationSpan wrap seconds =
    let ticksPerSecond = bigint TimeSpan.TicksPerSecond
    let ticksPerDay = bigint TimeSpan.TicksPerDay
    let ticks =
        match seconds with
        | Expression.Number n -> n.Numerator * ticksPerSecond / n.Denominator
        | _ ->
            match Expression.toFloat seconds with
            | Some n when Double.IsFinite n ->
                let seconds = if wrap then n % float (ticksPerDay / ticksPerSecond) else n
                bigint (seconds * float ticksPerSecond)
            | _ -> failwith "Temporal arithmetic needs a finite real duration."
    TimeSpan.FromTicks(int64 (if wrap then ticks % ticksPerDay else ticks))

let private unitKind (value: Units.Units) =
    match physicsKinds.TryGetValue value.Unit with
    | true, PhysicsUnits.Unitless -> "a number"
    | true, PhysicsUnits.Time -> "a duration"
    | true, kind -> $"a {(string kind).ToLowerInvariant()} quantity"
    | _ -> "a quantity with a unit"

let private shiftTemporal (scope: Scope) subtract temporalFirst value amount =
    let sign = if subtract then -1 else 1
    let zone = scope.Zone
    let elapsed (instant: DateTimeOffset) seconds =
        let shifted = instant.ToUniversalTime().Add(durationSpan false seconds)
        let local = TimeZoneInfo.ConvertTime(shifted, zone)
        // ConvertTime clamps if the target local date is outside the supported range.
        if local.UtcTicks <> shifted.UtcTicks then failwith "Temporal result is out of range."
        TemporalValue.DateTime local
    let atMidnight (date: DateOnly) = resolveLocal false zone (date.ToDateTime TimeOnly.MinValue)
    temporalRange (fun () ->
        match value, amount with
        | TemporalValue.Date date, CalendarSpan(months, _) ->
            TemporalValue.Date(date.AddMonths(int (bigint sign * months)))
        | TemporalValue.DateTime instant, CalendarSpan(months, _) ->
            instant.DateTime.AddMonths(int (bigint sign * months)) |> resolveLocal false zone |> TemporalValue.DateTime
        | _ ->
            let quantity = amount |> asUnitExpr (if subtract then "subtract" else "add") |> evalUnitValue
            if quantity.Unit <> Units.sec.Unit then
                let temporal, other = temporalKind value, unitKind quantity
                let left, right = if temporalFirst then temporal, other else other, temporal
                failwithf "Cannot %s %s and %s. Use a duration such as 3 days." (if subtract then "subtract" else "add") left right
            let seconds = Expression.simplify (if subtract then -quantity.Quantity else quantity.Quantity)
            match value, seconds with
            | TemporalValue.Date date, Expression.Number n
                when n.IsInteger && n.Numerator % 86400I = 0I ->
                TemporalValue.Date(date.AddDays(int (n.Numerator / 86400I)))
            | TemporalValue.Date date, _ -> elapsed (atMidnight date) seconds
            | TemporalValue.Time time, _ -> TemporalValue.Time(time.Add(durationSpan true seconds))
            | TemporalValue.DateTime instant, _ -> elapsed instant seconds)

let private addOrSubtract (scope: Scope) subtract left right =
    let operation = if subtract then "subtract" else "add"
    let unsupported l r = failwithf "Cannot %s %s and %s." operation l r
    let difference span = Difference(span, DayHourMinute)
    let instantDifference (left: DateTimeOffset) (right: DateTimeOffset) = difference (left - right)
    let local (date: DateOnly) time = resolveLocal false scope.Zone (date.ToDateTime time)
    let onLineDate time = local (DateOnly.FromDateTime scope.Now.DateTime) time
    match left, right with
    | TemporalValue l, TemporalValue r ->
        match subtract, l, r with
        | true, TemporalValue.Date a, TemporalValue.Date b ->
            let ticks = int64 (a.DayNumber - b.DayNumber) * TimeSpan.TicksPerDay
            Difference(TimeSpan.FromTicks ticks, WholeDays)
        | true, TemporalValue.Time a, TemporalValue.Time b ->
            let ticks = (a.Ticks - b.Ticks + TimeSpan.TicksPerDay) % TimeSpan.TicksPerDay
            difference (TimeSpan.FromTicks ticks)
        | true, TemporalValue.DateTime a, TemporalValue.DateTime b -> instantDifference a b
        | true, TemporalValue.Time a, TemporalValue.DateTime b -> instantDifference (onLineDate a) b
        | true, TemporalValue.DateTime a, TemporalValue.Time b -> instantDifference a (onLineDate b)
        | true, TemporalValue.Date a, TemporalValue.DateTime b -> instantDifference (local a TimeOnly.MinValue) b
        | true, TemporalValue.DateTime a, TemporalValue.Date b -> instantDifference a (local b TimeOnly.MinValue)
        | _ -> unsupported (temporalKind l) (temporalKind r)
    | TemporalValue value, amount -> TemporalValue(shiftTemporal scope subtract true value amount)
    | amount, TemporalValue value when not subtract -> TemporalValue(shiftTemporal scope false false value amount)
    | amount, TemporalValue value ->
        unsupported (amount |> asUnitExpr operation |> evalUnitValue |> unitKind) (temporalKind value)
    | l, r ->
        let a = asUnitExpr operation l
        let b = asUnitExpr operation r
        UnitValue(Units.UnitsExpr.Add(a, if subtract then -b else b))

/// simplify at the full and fuller levels runs bounded. The lighter levels are quick.
let private simplifyIn (scope: Scope) level (value: Expression) =
    match level with
    | SimplificationLevel.Mid -> scope.Bounded "simplify full" [ value ] (fun () -> value.simplify level)
    | SimplificationLevel.High -> scope.Bounded "simplify fuller" [ value ] (fun () -> value.simplify level)
    | _ -> value.simplify level

let private boundedBuiltins = [ "expand"; "factor" ]

/// Applies a builtin. The arity is checked before any bounded run, so a malformed call reports
/// its arity error under any limit. expand and factor run bounded.
let private applyBuiltinIn (scope: Scope) name (values: Expression list) =
    validateBuiltinArity name (List.length values)
    match boundedBuiltins |> List.tryFind (fun command -> System.String.Equals(command, name, StringComparison.OrdinalIgnoreCase)) with
    | Some command -> scope.Bounded command values (fun () -> applyBuiltin name values)
    | None -> applyBuiltin name values

let rec private evalUnitExpr (scope: Scope) =
    let evaluate e = evalUnitExpr scope e
    let inUnits operation e = evaluate e |> asUnitExpr operation
    function
    | Number n -> UnitValue(Units.UnitsExpr.Const n)
    | Temporal literal -> TemporalValue(temporalLiteral scope literal)
    | CalendarMonths(months, coefficient, unit) -> CalendarSpan(months, coefficient * unitLiteralValue unit)
    | UnitExpr(Number(Expression.Number _ as n), unit) -> UnitValue(Units.UnitsExpr.Val(n * unitLiteralValue unit))
    | UnitExpr(expr, unit) ->
        UnitValue(Units.UnitsExpr.Mul(inUnits "unit attachment" expr, Units.UnitsExpr.Val(unitLiteralValue unit)))
    | Add(a, b) -> addOrSubtract scope false (evaluate a) (evaluate b)
    | Subtract(a, b) -> addOrSubtract scope true (evaluate a) (evaluate b)
    | Multiply(a, b) -> UnitValue(Units.UnitsExpr.Mul(inUnits "multiplication" a, inUnits "multiplication" b))
    | Divide(a, b) -> UnitValue(Units.UnitsExpr.Div(inUnits "division" a, inUnits "division" b))
    | Power(a, b) -> UnitValue(Units.UnitsExpr.Pow(inUnits "power" a, inUnits "power" b))
    | Modulo(a, b) ->
        let left = inUnits "mod" a |> evalUnitValue
        let right = inUnits "mod" b |> evalUnitValue
        if left.Unit <> 1Q || right.Unit <> 1Q then invalidModulo ()
        UnitValue(Units.UnitsExpr.Const(modulo left.Quantity right.Quantity))
    | Variable(Identifier(Symbol s)) ->
        match scope.Var s with
        | Some expr -> evaluate expr
        | None when knownUnits.ContainsKey s -> UnitValue(Units.UnitsExpr.Val(unitLiteralValue knownUnits.[s]))
        | None when scope.IsCustomUnit s -> UnitValue(Units.UnitsExpr.Val(Units.Units(s)))
        | None -> UnitValue(Units.UnitsExpr.Var s)
    | Variable v -> UnitValue(Units.UnitsExpr.Const v)
    | Simplify(level, body) ->
        let value = inUnits "simplify" body |> evalUnitValue
        if value.Unit = 1Q then UnitValue(Units.UnitsExpr.Const(simplifyIn scope level value.Quantity))
        else failwith "simplify: unit-bearing arguments are not supported"
    | FunctionCall(name, args) ->
        validateBuiltinArity name (List.length args)
        let values = args |> List.map (inUnits name >> evalUnitValue)
        match name.ToLowerInvariant(), values with
        | "round", [ value ] -> UnitValue(Units.UnitsExpr.Val(Units.Units.Round(0, value)))
        | "round", [ value; precision ] ->
            match precision.Unit, Expression.simplify precision.Quantity with
            | dimension, Expression.Number n when dimension = 1Q && n.IsInteger && n >= 0N && n <= 15N ->
                UnitValue(Units.UnitsExpr.Val(Units.Units.Round(int n.Numerator, value)))
            | _ -> failwith "round: the precision must be a dimensionless integer from 0 to 15"
        | "sqrt", [ value ] when value.Unit <> 1Q -> UnitValue(Units.UnitsExpr.Val(Units.Units.Sqrt value))
        | _, values when values |> List.forall (fun value -> value.Unit = 1Q) ->
            values |> List.map (fun value -> value.Quantity) |> applyBuiltinIn scope name |> Units.UnitsExpr.Const |> UnitValue
        | _ -> failwithf "%s: unit-bearing arguments are not supported" name
    | Call(Variable(Identifier(Symbol name)), args) ->
        match scope.Fun name with
        | Some(ps, body) ->
            let argc = List.length args
            let arity = List.length ps
            if arity <> argc then
                failwithf "Arity mismatch: %s expects %d args, got %d" name arity argc
            else
                let env = List.zip ps args |> Map.ofList
                evaluate (substitute env body)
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
        | UnitExpr _ | Temporal _ | CalendarMonths _ -> None
        | Add(a, b) -> opfun (+) (eval a) (eval b)
        | Subtract(a, b) -> opfun (-) (eval a) (eval b)
        | Multiply(a, b) -> opfun (*) (eval a) (eval b)
        | Divide(a, b) -> opfun (/) (eval a) (eval b)
        | Modulo(a, b) -> opfun modulo (eval a) (eval b)
        | Power(a, b) -> opfun (fun a b -> a ** b) (eval a) (eval b)
        | Variable(Identifier(Symbol s)) when (scope.Var s).IsSome -> eval (scope.Var s).Value
        | Variable v -> Some v
        | Differential(Variable(Identifier(Symbol name) as variable), body) ->
            let symbolicScope =
                { scope with Var = fun s -> if s = name then None else scope.Var s }
            evalExpr symbolicScope body |> Option.map (diff variable)
        | Differential _ -> failwith "Differentiation requires a symbolic variable; differentiate before substituting a numeric argument."
        | Log(base_, arg) -> Option.map2 (fun b a -> Expression.Log(b, a)) (eval base_) (eval arg)
        | Simplify(level, body) -> eval body |> Option.map (simplifyIn scope level)
        | FunctionCall(f, args) ->
            let values = List.map eval args
            if List.forall Option.isSome values then Some(applyBuiltinIn scope f (List.map Option.get values))
            else None
        | Call(Variable(Identifier(Symbol name)), args) ->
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

let private unitTarget (u: UnitExpr) = u, unitExprToUnits (u.Simplify())

let private defaultDifference span format =
    let value = duration span
    let days = unitTarget knownUnits.["day"]
    match format with
    | WholeDays ->
        let count = conversionCount days value
        let label = if count = 1Q || count = -1Q then "day" else "days"
        String(sprintf "%s %s" (fmt count) label)
    | DayHourMinute when span = TimeSpan.Zero -> String "0 min"
    | DayHourMinute ->
        let minutes = unitTarget knownUnits.["min"]
        let targets = [days; unitTarget knownUnits.["hr"]; minutes]
        let label u = if u = fst minutes then "min" else unitLabel u
        String(toCompoundUnits targets value |> prettifyCompoundUnits label)

let rec evalStatement (scope: Scope) =
    let evalWithScope = evalStatement
    let evalStatement e = evalStatement scope e
    let evalExpr = evalExpr scope
    let evalUnitExpr e = evalUnitExpr scope e
    let inUnits operation e = evalUnitExpr e |> asUnitExpr operation
    function
    | DefineFunction(name, _, _) -> EvaluationError(sprintf "%s can only be defined at the start of a line" name)
    | Assign(name, _) -> EvaluationError(sprintf "%s can only be assigned at the start of a line" name)

    | Call(Variable(Identifier(Symbol name)), args) ->
        match scope.Fun name with
        | Some(ps, body) ->
            if List.length ps <> List.length args then
                EvaluationError(sprintf "Arity mismatch: %s expects %d args, got %d" name (List.length ps) (List.length args))
            else
                let env = List.zip ps args |> Map.ofList
                evalStatement (substitute env body)
        | None ->
            EvaluationError(sprintf "Unknown function: %s" name)
    // trace-impl: evaluator pending
    | Call _ | Lambda _ | Expr.List _ | Trace _ | Recorded _ | Hold _ | Open _ as e -> notImplemented e

    | DefineUnit _ -> NoExpression
    | ForcedUnitOutput(e, u) ->
        let _, target = unitTarget u
        let value = inUnits "unit conversion" e |> evalUnitValue |> applyCurrencyFriction [target]
        ForcedUnitExpression(conversionCount (u, target) value, u, target)
    | ForcedCompoundUnitOutput(e, us) ->
        let targets = us |> List.map unitTarget
        let value = inUnits "unit conversion" e |> evalUnitValue |> applyCurrencyFriction (targets |> List.map snd)
        ForcedUnitCompoundExpr(toCompoundUnits targets value)
    | FormatFloat _ as e ->
        match evalExpr e with
        | Some v -> PureExpression v
        | None -> PureExpression (Expression.Symbol "Could not format as float.")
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
        | None ->
            match evalUnitExpr e with
            | TemporalValue value -> TemporalExpression value
            | Difference(span, format) -> defaultDifference span format
            | value -> UnitExpression(value |> asUnitExpr "evaluation" |> evalUnitValue)

let private limitText (limit: TimeSpan) =
    if limit.Ticks % TimeSpan.TicksPerSecond = 0L then sprintf "%d s" (int64 limit.TotalSeconds)
    else sprintf "%g ms" limit.TotalMilliseconds

/// Lookups for one computation, and the notes it produced. Reading the maps through the token
/// registers them as dependencies of the adaptive value being computed, so it re-runs when they
/// change. The scalar and unit passes over a line share one scope, and its memo runs each bounded
/// command on each input once. The memo and the notes change only on the evaluating thread,
/// after the session's lane returns, so an abandoned call never touches them.
let private scopeOf (env: Env) now (token: AdaptiveToken) : Scope * (unit -> string list) =
    let memo = Collections.Generic.Dictionary<string * Expression list, Expression>(HashIdentity.Structural)
    let notes = ResizeArray<string>()
    let bounded command (inputs: Expression list) f =
        let key = command, inputs
        match memo.TryGetValue key with
        | true, value -> value
        | _ ->
            let value =
                match env.TryRunBounded f with
                | Some(Completed value) -> value
                | Some TimedOut ->
                    notes.Add(sprintf "%s reached the %s time limit and returned its input unchanged." command (limitText env.Limit))
                    List.head inputs
                | None ->
                    notes.Add(sprintf "%s returned its input unchanged because an earlier simplify, expand or factor call has not finished." command)
                    List.head inputs
            memo.[key] <- value
            value
    { Var = fun name -> (env.Var name).GetValue token
      Fun = fun name -> (env.Fun name).GetValue token
      IsCustomUnit = fun name -> (env.IsCustomUnit name).GetValue token
      Now = now
      Zone = env.Zone
      Bounded = bounded },
    fun () -> List.ofSeq notes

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
        | Number _ | Variable _ | Temporal _ | CalendarMonths _ -> Set.empty
        | FormatFloat e | FormatToEnglish(e, _) | DefineFunction(_, _, e) | Assign(_, e) | Simplify(_, e) -> go e
        | Add(a, b) | Subtract(a, b) | Multiply(a, b) | Divide(a, b) | Modulo(a, b) | Power(a, b)
        | Log(a, b) | Equation(a, b) | SolveFor(_, a, b) | Differential(a, b) -> Set.union (go a) (go b)
        | FunctionCall(_, args) -> Set.unionMany (List.map go args)
        | Call(target, args) -> Set.unionMany (List.map go (target :: args))
        // trace-impl: evaluator pending
        | Lambda _ | Expr.List _ | Trace _ | Recorded _ | Hold _ | Open _ as e -> notImplemented e
    go expr

/// Evaluates a parsed line against `env`. Definitions, assignments and custom units update
/// `env` at once; every other line, and the value shown for an assignment, is a live result
/// that changes when a binding it read changes. Errors raised with failwith, such as a built-in
/// called with the wrong number of arguments, come back as an EvaluationError instead of an
/// exception. Each result comes with the notes of the evaluation that produced it, such as a
/// simplify that reached the session's time limit and returned its input unchanged.
let evalLiveWithNotes (env: Env) (e: Expr) : aval<ExpressionChoice * string list> =
    let constant choice = AVal.constant (choice, [])
    try
        let live e =
            AVal.custom (fun token ->
                match (try Ok(scopeOf env (env.ReadClock()) token)
                       with Microsoft.FSharp.Core.Operators.Failure msg -> Error msg) with
                | Error msg -> EvaluationError msg, []
                | Ok(scope, notes) ->
                    let result =
                        try evalStatement scope e
                        with Microsoft.FSharp.Core.Operators.Failure msg -> EvaluationError msg
                    result, notes ())
        env.AddCustomUnits(customUnitsIn e)
        match e with
        | DefineFunction(name, ps, body) ->
            env.Define(name, ps, body)
            constant (String(sprintf "defined %s/%d" name ps.Length))
        | Assign(name, body) ->
            match findCycle env name body with
            | Some path -> constant (EvaluationError(sprintf "%s would be circular: %s" name (String.concat " -> " path)))
            | None ->
                env.Assign(name, captureRelativeWords (env.ReadClock()) body)
                live (Variable(Expression.Symbol name))
        | e -> live e
    with Microsoft.FSharp.Core.Operators.Failure msg -> constant (EvaluationError msg)

/// The live result without its notes.
let evalLive (env: Env) (e: Expr) : aval<ExpressionChoice> = evalLiveWithNotes env e |> AVal.map fst

/// One-shot evaluation for a REPL: the live result, forced once.
let eval (env: Env) e = evalLive env e |> AVal.force
