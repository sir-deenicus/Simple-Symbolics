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

/// The requested unit's label in the requested format (LaTeX when isLatex, infix otherwise),
/// without converting it or attaching a quantity.
let unitLabelIn isLatex (unitExpr: UnitExpr) =
    Units.UnitDisplay.format isLatex (unitExprToBasis (unitExpr.Simplify())).Notation

/// The requested unit's label in the current format, without converting it or attaching a quantity.
let unitLabel (unitExpr: UnitExpr) =
    unitLabelIn (expressionFormat = LatexFormat) unitExpr

/// One parsed unit, before applying a literal's coefficient. The value keeps the unit's complete
/// scale, and its display basis is the parsed label, such as km, so that errors name the unit as written.
let private unitLiteralValue (unit: UnitExpr) =
    let basis = unitExprToBasis (unit.Simplify())
    if Units.UnitDisplayBasis.isUsableScale basis.Scale then Units.Units.FromBasis basis
    else failwith "unit literal: the unit must have a nonzero finite numeric scale"

/// A unit's label with its kind in brackets, such as "m (length)". A dimension the registered
/// units do not name, such as a custom unit, leaves the label alone.
let private describeUnit (label: string) (unit: Units.Units) =
    match Units.trylookupUnit unit.Unit with
    | "" -> label
    | kind -> $"{label} ({kind.ToLowerInvariant()})"

/// The count of target units in source. The target keeps its parsed form, so that an error names it as written.
let conversionCount (targetExpr: UnitExpr, target: Units.Units) (source: Units.Units) =
    match Units.toUnitQuantity target source with
    | Some count -> count
    | None ->
        failwithf "Cannot convert %s to %s" (describeUnit source.UnitLabel source) (describeUnit (unitLabel targetExpr) target)

/// Applies the internal exchange cost once before an explicit currency conversion.
let private applyCurrencyFriction (targets: Units.Units list) (source: Units.Units) =
    let differsFromSource (target: Units.Units) =
        match source.DisplayBasis with
        | Some basis -> Units.UnitDisplayBasis.coefficient basis target.Quantity <> 1Q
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

let private prettifyCompoundUnits label (values: (Expression * 'Unit) list) =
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
    |> List.mapi (fun i (qty, unit) ->
        let qty = if negative && i > 0 then magnitude qty else qty
        let qtyStr =
            match qty with
            | Expression.Number n when n.IsInteger ->
                let i = BigRational.ToBigInt n
                i.ToString()
            | Expression.Number _ -> fmt (Rational.round(qty, 3))
            | Approximation (Real r) -> r.ToString("0.###", Globalization.CultureInfo.InvariantCulture)
            | _ -> fmt qty
        sprintf "%s %s" qtyStr (label unit))
    |> String.concat ", "

[<RequireQualifiedAccess>]
type TemporalValue =
    | Date of DateOnly
    | Time of TimeOnly
    | DateTime of DateTimeOffset

let private functionMessage count =
    if count = 1 then "a function of one argument; pipe a value into it with |>"
    else sprintf "a function of %d arguments. Apply it with a call." count

let private listConsumers = "a list can be used with trace, map or fold"

/// Written text with each run of whitespace that holds a line break collapsed to one space.
let private onOneLine (text: string) = System.Text.RegularExpressions.Regex.Replace(text, @"\s*\n\s*", " ")

let rec private printValue = function
    | Scalar e -> fmt e
    | Eqn q -> string q
    | Fn((_, parameters), _) -> functionMessage (1 + List.length parameters)
    | Formula _ -> functionMessage 1
    | Listed entries -> listText entries

and private listItemText text = function
    | Evaluated value -> printValue value
    | _ -> onOneLine text

/// A list displays source text for written entries and the value for computed entries.
and private listText (entries: ListEntry list) =
    entries
    |> List.map (function
        | Item(text, entry, None) -> listItemText text entry
        | Item(text, entry, Some label) -> sprintf "%s, \"%s\"" (listItemText text entry) label
        | Text comment -> sprintf "\"%s\"" comment)
    |> String.concat "; "
    |> sprintf "[%s]"

[<RequireQualifiedAccess>]
type FormattedCoefficient =
    | Rounded of shown: Expression
    | English of value: Expression * phrase: string

[<RequireQualifiedAccess>]
type DateDifferenceDisplay =
    | WholeDays of count: Expression
    | DayHourMinute of days: Expression * hours: Expression * minutes: Expression

type ExpressionChoice =
    | NoExpression
    | FunctionValue of argumentCount: int
    | ListValue of ListEntry list
    | UnitExpression of Units.Units
    | ForcedUnitExpression of Expression * UnitExpr * Units.Units
    | ForcedUnitCompoundExpr of (Expression * (UnitExpr * Units.Units)) list
    | FormattedQuantity of FormattedCoefficient * Units.QuantityNotation
    | PureExpression of MathNet.Symbolics.Expression
    | TemporalExpression of TemporalValue
    | DateDifference of DateDifferenceDisplay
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
        | FunctionValue count -> functionMessage count
        | ListValue entries -> listText entries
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
            let formatted = prettifyCompoundUnits (fst >> unitLabel) results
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
        | FormattedQuantity(coefficient, notation) ->
            match coefficient with
            | FormattedCoefficient.Rounded shown ->
                Units.formatQuantityNotation (fun value -> value, fmt value) shown notation
            | FormattedCoefficient.English(value, phrase) ->
                let shown = Expression.toFloat value |> Option.map ofFloat |> Option.defaultValue value
                Units.formatQuantityNotation (fun value -> value, phrase.Replace(" ", space())) shown notation
        | PureExpression e -> fmt e
        | TemporalExpression(TemporalValue.Date d) -> d.ToString("yyyy-MM-dd (dddd)", culture)
        | TemporalExpression(TemporalValue.Time t) -> t.ToString(clockFormat t.Second, culture)
        | TemporalExpression(TemporalValue.DateTime t) ->
            t.ToString("yyyy-MM-dd " + clockFormat t.Second + " (dddd)", culture)
        | DateDifference(DateDifferenceDisplay.WholeDays count) ->
            let label = if count = 1Q || count = -1Q then "day" else "days"
            sprintf "%s %s" (fmt count) label
        | DateDifference(DateDifferenceDisplay.DayHourMinute(days, hours, minutes)) ->
            let formatted = prettifyCompoundUnits id [ days, "day"; hours, "hr"; minutes, "min" ]
            if formatted = "" then "0 min" else formatted
        | String s | EvaluationError s -> s

    static member PrettyPrint(e: ExpressionChoice) = e.PrettyPrint()

type SymbolicFormula = SimpleSymbolics.MathLang.Types.SymbolicFormula
type Value = SimpleSymbolics.MathLang.Types.Value

let private limitText (limit: TimeSpan) =
    if limit.Ticks % TimeSpan.TicksPerSecond = 0L then sprintf "%d s" (int64 limit.TotalSeconds)
    else sprintf "%g ms" limit.TotalMilliseconds

/// Why a time-limited command, named by its command label, returned its fallback.
type TimeLimitNote =
    /// The deadline passed before the command returned, so the command returned its fallback.
    /// A zero limit returns the fallback without starting the command; a positive limit
    /// abandons a command that reaches it.
    | ReachedLimit of command: string * limit: TimeSpan
    /// The command did not run, because an earlier time-limited call still occupies the lane.
    | LaneOccupied of command: string

    /// The sentence the REPL and the file runner print after "Note: ".
    member note.Text =
        match note with
        | ReachedLimit(command, limit) ->
            sprintf "%s reached the %s time limit and returned its input unchanged." command (limitText limit)
        | LaneOccupied command ->
            sprintf "%s returned its input unchanged because an earlier time-limited call has not finished." command

[<RequireQualifiedAccess>]
type TraceObservation =
    | ScalarSteps of Map<int, ExpressionChoice>
    | UnitOrDatePass

/// Written trace items and the observations from one evaluation. Position zero is the start.
type LineTrace =
    { StartText: string
      Entries: ListEntry list
      FailedAt: int option
      Observation: TraceObservation }

/// The start as written, without one pair of parentheses that encloses all of it.
let private startAsWritten (text: string) =
    let depths =
        text |> Seq.scan (fun depth c -> match c with '(' -> depth + 1 | ')' -> depth - 1 | _ -> depth) 0
    let enclosed =
        text.Length >= 2 && text.EndsWith ")"
        && depths |> Seq.skip 1 |> Seq.take (text.Length - 1) |> Seq.forall (fun depth -> depth > 0)
    if enclosed then text.Substring(1, text.Length - 2).Trim() else text

/// Formats a trace's observed values and written entries for the text transcript.
let private renderBlock (trace: LineTrace) =
    let writtenStart () = startAsWritten trace.StartText
    match trace.Observation with
    | TraceObservation.UnitOrDatePass ->
        if trace.FailedAt = Some 0 then [ writtenStart () ]
        else [ writtenStart (); "steps with units or dates are not shown" ]
    | TraceObservation.ScalarSteps values ->
        let recorded position = Map.tryFind position values |> Option.map (fun value -> value.PrettyPrint())
        let item (position, entry) =
            match entry, recorded position with
            | Text comment, _ -> [ sprintf "%d: %s" position comment ]
            | Item(_, _, Some label), Some value -> [ sprintf "%d: %s:" position label; sprintf "⟹ %s" value ]
            | Item(_, _, None), Some value -> [ sprintf "%d: ⟹ %s" position value ]
            | Item(text, expr, Some label), None -> [ sprintf "%d: %s: %s" position label (listItemText text expr) ]
            | Item(text, expr, None), None -> [ sprintf "%d: %s" position (listItemText text expr) ]
        let start = recorded 0 |> Option.defaultWith writtenStart
        let items =
            trace.Entries
            |> List.mapi (fun i entry -> i + 1, entry)
            |> List.takeWhile (fun (position, _) -> trace.FailedAt |> Option.forall (fun failed -> position < failed))
            |> List.collect item
        start :: items

/// One evaluated line, with its optional trace and time-limit notes.
type LineOutcome =
    { Trace: LineTrace option
      Result: ExpressionChoice
      TimeLimitNotes: TimeLimitNote list }

    member line.Block =
        match line.Trace with
        | Some trace -> renderBlock trace
        | None -> []

    /// The time-limit notes as the sentences the REPL and the file runner print.
    member line.Notes = line.TimeLimitNotes |> List.map _.Text

/// What the evaluator sees while computing one result. The lookups go through the adaptive
/// token the result is being built with, which is what records its dependencies.
type Scope =
    { Var: string -> Expr option
      Fun: string -> (string list * Expr) option
      Now: DateTimeOffset
      Zone: TimeZoneInfo
      FreshFormulaParameter: unit -> string
      ConvertNamedFormula: string -> (unit -> SymbolicFormula option) -> SymbolicFormula option
      /// Runs a time-limited call, such as expand or sum, named by its command label, on its
      /// input expressions. The fallback is the value when the call times out or the session's
      /// lane is occupied, such as the expression that expand transforms or the held sum. A
      /// fallback adds a TimeLimitNote to the line: ReachedLimit for a timeout, LaneOccupied for
      /// an occupied lane.
      Bounded: string -> Expression list -> Expression -> (Threading.CancellationToken -> Expression) -> Expression
      /// Receives the result of a trace line's item at its position when the calculation
      /// computes the item. Every other evaluation ignores the result.
      Record: int -> ExpressionChoice -> unit }

let private choiceOf = function
    | Scalar e -> PureExpression e
    | Eqn q -> EquationExpression q
    | Fn((_, parameters), _) -> FunctionValue(1 + List.length parameters)
    | Formula _ -> FunctionValue 1
    | Listed entries -> ListValue entries

/// The expression that an operation needs, or the failure that names what it received instead.
let private scalarOf operation = function
    | Scalar e -> e
    | Eqn _ -> failwithf "%s cannot use an equation here" operation
    | Fn _ | Formula _ -> failwithf "%s needs a value, not a function" operation
    | Listed _ -> failwith listConsumers

/// A list or a function fails at once, even beside a value that needs the unit evaluator, so
/// the unit evaluator never retries such a line.
let private rejectNonScalar operation (values: Value option list) =
    for value in values do
        match value with
        | Some(Fn _ | Formula _ | Listed _ as v) -> scalarOf operation v |> ignore
        | _ -> ()

/// A scalar operation on a value, applied to each side of an equation through Equation.Apply.
let private perSide operation (f: Expression -> Expression) = function
    | Eqn q -> Eqn(Equations.Equation.Apply f q)
    | value -> Scalar(f (scalarOf operation value))

/// An arithmetic operator, with the library's Equation operator for each order it defines.
type private Operator =
    { Operation: string
      OnScalars: Expression -> Expression -> Expression
      EquationFirst: (Equations.Equation -> Expression -> Equations.Equation) option
      EquationSecond: (Expression -> Equations.Equation -> Equations.Equation) option }

let private applyOperator (op: Operator) (a: Value) (b: Value) =
    let unsupported () = Scalar(op.OnScalars (scalarOf op.Operation a) (scalarOf op.Operation b))
    match a, b with
    | Scalar x, Scalar y -> Scalar(op.OnScalars x y)
    | Eqn _, Eqn _ -> failwith "arithmetic between two equations is not supported"
    | Eqn q, Scalar y -> match op.EquationFirst with Some f -> Eqn(f q y) | None -> unsupported ()
    | Scalar x, Eqn q -> match op.EquationSecond with Some f -> Eqn(f x q) | None -> unsupported ()
    | _ -> unsupported ()


/// A node without the Recorded wrappers at its top. A form that reads a node's syntax reads the
/// written node, and a form that then computes the node computes the original, wrapper included,
/// so a trace line still records every item that the calculation computes.
let rec written expr =
    match expr with
    | Recorded(_, inner) -> written inner
    | _ -> expr

/// How the dependency walk reads one argument of a call.
type private ArgumentRole =
    /// An operand that can name a user function, as in D and compose: the walk follows the
    /// named function's body.
    | AlgebraOperand
    /// A value, such as a bound or a number argument: the walk reads the names in the argument.
    | ValueOperand
    /// Any other argument, which the callee may apply as a function: the walk reads the names in
    /// the argument and follows a named function's body.
    | ApplicableOperand

/// The role of each argument position of a call to `target`. A partial call consumes the
/// positions its arguments supply, so a later call's position i is the partial's position
/// i + count. `supplied` counts the arguments applied directly to the target, because a
/// builtin's roles depend on the count its call needs.
let rec private argumentRoles resolveName supplied target : int -> ArgumentRole =
    match written target with
    | Variable(Identifier(Symbol name)) -> resolveName name supplied
    | Call(target, args) ->
        let count = List.length args
        let roles = argumentRoles resolveName count target
        fun position -> roles (position + count)
    | _ -> fun _ -> ApplicableOperand

let private algebraName = function
    | Variable(Identifier(Symbol name)) -> Some name
    | _ -> None

let rec private mapLeaves replace expr =
    match expr with
    | Variable _ | Number _ | Temporal _ | CalendarMonths _ | DefineUnit _ -> replace expr
    | _ -> mapChildren (mapLeaves replace) expr

let private parameterNames ((head, tail): LambdaParameter * LambdaParameter list) =
    head.SymbolName :: List.map (fun p -> p.SymbolName) tail

/// Every name that occurs in an expression, bound or free.
let rec private namesIn expr =
    let own =
        match expr with
        | Variable(Identifier(Symbol s)) -> Set.singleton s
        | Lambda(parameters, _) -> Set.ofList (parameterNames parameters)
        | DefineFunction(_, ps, _) -> Set.ofList ps
        | _ -> Set.empty
    subexpressions expr |> List.fold (fun names e -> Set.union names (namesIn e)) own

/// Generated parameter names, such as `_2`, that are not in `used`. Identifiers start with a
/// letter, so a generated name never clashes with a user name.
let private freshNames count (used: Set<string>) =
    Seq.initInfinite (fun i -> sprintf "_%d" (i + 1))
    |> Seq.filter (fun name -> not (used.Contains name))
    |> Seq.take count
    |> List.ofSeq

let private variable name = Variable(Expression.Symbol name)

/// Replaces free names in both a call target and its arguments. The lambda's parameter group
/// shadows replacements of the same names. Each parameter that a replacement mentions gets
/// its own fresh name, so the lambda cannot capture that replacement.
let rec substitute (env: Map<string, Expr>) expr =
    match expr with
    | Variable(Identifier(Symbol s)) -> env.TryFind s |> Option.defaultValue expr
    | Lambda(((head, tail) as parameters), body) ->
        let names = parameterNames parameters
        let env = List.fold (fun (bindings: Map<string, Expr>) name -> bindings.Remove name) env names
        if env.IsEmpty then expr
        else
            let replacementNames = env |> Seq.map (fun binding -> namesIn binding.Value) |> Set.unionMany
            let conflicts = List.filter (fun name -> replacementNames.Contains name) names
            match conflicts with
            | [] -> Lambda(parameters, substitute env body)
            | _ ->
                let keys = env |> Seq.map (fun binding -> binding.Key) |> Set.ofSeq
                let used = Set.unionMany [ Set.ofList names; replacementNames; keys; namesIn body ]
                let renamings = List.zip conflicts (freshNames conflicts.Length used) |> Map.ofList
                let rename p =
                    match Map.tryFind p.SymbolName renamings with
                    | Some name -> { p with SymbolName = name }
                    | None -> p
                let env = Map.fold (fun (bindings: Map<string, Expr>) oldName newName ->
                    bindings.Add(oldName, variable newName)) env renamings
                Lambda((rename head, List.map rename tail), substitute env body)
    | _ -> mapChildren (substitute env) expr

/// Fails when D's variable has a binding. The check never evaluates the binding.
let private requireFree (scope: Scope) name =
    if (scope.Var name).IsSome then
        failwithf "%s is assigned; write open %s to use %s as a variable again" name name name

/// A builtin that the parser builds into its own node, such as D's Differential. Receive checks
/// the arguments when the call receives them, before the call is complete.
type private SyntaxRow =
    { Name: string
      Required: int
      Receive: Scope -> Expr list -> unit
      Build: Expr list -> Expr }

/// An equation builtin. Its last argument is the equation, and its leading arguments name the
/// functions that Run applies to the sides.
type private EquationRow =
    { Count: int
      Run: (Expression -> Expression) list -> Equations.Equation -> Value }

/// A named builtin with function operands.
[<RequireQualifiedAccess>]
type private NamedOperation =
    | Compose
    | Sum
    | Integrate
    | Map
    | Fold

let private operationName = function
    | NamedOperation.Compose -> "compose"
    | NamedOperation.Sum -> "sum"
    | NamedOperation.Integrate -> "integrate"
    | NamedOperation.Map -> "map"
    | NamedOperation.Fold -> "fold"

let private operationCountRange = function
    | NamedOperation.Compose | NamedOperation.Map -> 2, 2
    | NamedOperation.Sum | NamedOperation.Fold -> 3, 3
    | NamedOperation.Integrate -> 2, 3

type private Callable =
    | TableBuiltin of name: string * Builtin
    | EquationBuiltin of name: string * EquationRow
    | SyntaxBuiltin of SyntaxRow
    | NamedBuiltin of NamedOperation
    /// Full calls substitute into the body. A partial keeps the target for its later call.
    | Function of name: string * target: Expr * parameters: string list * body: Expr
    | FormulaFunction of name: string * SymbolicFormula

/// The smallest accepted count at or above the supplied count. A greater count calls for a
/// partial, and None means that the call has too many arguments.
let private nextAcceptedCount callable supplied =
    let minCount, maxCount =
        match callable with
        | TableBuiltin(_, builtin) -> builtin.MinArgs, builtin.MaxArgs
        | EquationBuiltin(_, row) -> row.Count, row.Count
        | SyntaxBuiltin row -> row.Required, row.Required
        | NamedBuiltin operation -> operationCountRange operation
        | Function(_, _, parameters, _) ->
            let count = List.length parameters
            count, count
        | FormulaFunction _ -> 1, 1
    if supplied > maxCount then None
    else Some(max supplied minCount)

/// A callback must complete at the supplied count, without becoming a partial.
let private acceptsCount callable count =
    nextAcceptedCount callable count = Some count

let private differentiation =
    { Name = "D"
      Required = 2
      Receive =
        fun scope args ->
            match written (List.head args) with
            | Variable(Identifier(Symbol name)) -> requireFree scope name
            | _ -> failwith "D expects the differentiation variable first: D(x, expression)"
      Build = fun args -> Differential(List.item 0 args, List.item 1 args) }

let private namedBuiltins =
    let noCheck (_: Scope) (_: Expr list) = ()
    let equationRows =
        [ "applyToLeft", { Count = 2; Run = fun fs q -> Eqn(Equations.Equation.ApplyToLeft (List.exactlyOne fs) q) }
          "applyToRight", { Count = 2; Run = fun fs q -> Eqn(Equations.Equation.ApplyToRight (List.exactlyOne fs) q) }
          "swap", { Count = 1; Run = fun _ q -> Eqn(Equations.Equation.swap q) }
          "eqLeft", { Count = 1; Run = fun _ q -> Scalar(Equations.Equation.left q) }
          "eqRight", { Count = 1; Run = fun _ q -> Scalar(Equations.Equation.right q) } ]
    let syntaxRows =
        [ differentiation
          { Name = "simplify"; Required = 1; Receive = noCheck
            Build = List.exactlyOne >> fun body -> Simplify(SimplificationLevel.Default, body) }
          { Name = "hold"; Required = 1; Receive = noCheck; Build = List.exactlyOne >> Hold } ]
    let operations =
        [ NamedOperation.Compose; NamedOperation.Sum; NamedOperation.Integrate
          NamedOperation.Map; NamedOperation.Fold ]
    let rows =
        [ for name, row in equationRows -> name, EquationBuiltin(name, row)
          for row in syntaxRows -> row.Name, SyntaxBuiltin row
          for operation in operations -> operationName operation, NamedBuiltin operation ]
    let implemented = rows |> List.map (fun (name, _) -> name.ToLowerInvariant()) |> set
    if implemented <> namedBuiltinNames then
        failwithf "Named builtins %A differ from the names the parser reserves %A" implemented namedBuiltinNames
    Collections.Generic.Dictionary<string, Callable>(dict rows, StringComparer.OrdinalIgnoreCase)

/// A name by commitment 5: the builtin of that name, else the user function of that name.
/// None means that the name reads as a variable, bound or not.
let private lookupName (funs: string -> (string list * Expr) option) (name: string) : Callable option =
    match builtins.TryGetValue name with
    | true, builtin -> Some(TableBuiltin(name, builtin))
    | _ ->
        match namedBuiltins.TryGetValue name with
        | true, callable -> Some callable
        | _ -> funs name |> Option.map (fun (ps, body) -> Function(name, variable name, ps, body))

/// The roles of the arguments of a call to `callable` with `supplied` arguments. A table builtin
/// reads values. Algebra operations distinguish function operands from bounds. Map and fold
/// apply the first argument as a callback and read the other arguments as values.
let private calleeRoles callable supplied : int -> ArgumentRole =
    let algebraAt slots otherwise position = if List.contains position slots then AlgebraOperand else otherwise
    match callable with
    | TableBuiltin _ -> fun _ -> ValueOperand
    | SyntaxBuiltin row when row.Name = differentiation.Name -> algebraAt [ 1 ] ValueOperand
    | SyntaxBuiltin row when row.Name = "simplify" -> algebraAt [ 0 ] ApplicableOperand
    | NamedBuiltin NamedOperation.Compose -> algebraAt [ 0; 1 ] ValueOperand
    | NamedBuiltin NamedOperation.Sum -> algebraAt [ 2 ] ValueOperand
    | NamedBuiltin NamedOperation.Integrate ->
        let formulaSlot = if nextAcceptedCount callable supplied = Some 2 then 1 else 2
        algebraAt [ formulaSlot ] ValueOperand
    | NamedBuiltin (NamedOperation.Map | NamedOperation.Fold) ->
        fun position -> if position = 0 then ApplicableOperand else ValueOperand
    | _ -> fun _ -> ApplicableOperand

/// The result of applying a callable to unevaluated arguments.
type private Applied =
    /// A completed call whose node or substituted body the evaluator computes.
    | Body of Expr
    | TableCall of name: string * Expr list
    | EquationCall of name: string * EquationRow * Expr list
    | NamedOperationCall of NamedOperation * Expr list
    | FormulaCall of SymbolicFormula * argument: Expr
    | Partial of Value

let private arityError callable count =
    let expects name n = failwithf "%s expects %d argument%s, got %d" name n (if n = 1 then "" else "s") count
    match callable with
    | TableBuiltin(name, _) -> validateBuiltinArity name count
    | EquationBuiltin(name, row) -> expects name row.Count
    | SyntaxBuiltin row -> expects row.Name row.Required
    | NamedBuiltin operation ->
        let name = operationName operation
        let minCount, maxCount = operationCountRange operation
        if minCount = maxCount then expects name minCount
        else failwithf "%s expects %d or %d arguments, got %d" name minCount maxCount count
    | FormulaFunction(name, _) -> expects name 1
    | Function(name, _, ps, _) -> failwithf "Arity mismatch: %s expects %d args, got %d" name ps.Length count

/// Applies a callable to arguments in the written order. Fewer arguments than required give a
/// partial: one generated parameter group wrapping the full call. More arguments than the
/// callable accepts give the arity error.
let private applyCallable (scope: Scope) (callable: Callable) (args: Expr list) : Applied =
    let count = List.length args
    match callable with
    | SyntaxBuiltin row -> row.Receive scope args
    | _ -> ()
    let accepted = nextAcceptedCount callable count
    match accepted with
    | Some required when required > count ->
        let partial targetNames complete =
            let argumentNames = args |> List.map namesIn |> Set.unionMany
            let names = freshNames (required - count) (Set.union argumentNames targetNames)
            let full = complete (args @ List.map variable names)
            let generated name = { SymbolName = name; SourceName = None }
            Partial(Fn((generated (List.head names), List.map generated (List.tail names)), full))
        match callable with
        | TableBuiltin(name, _) -> partial Set.empty (fun full -> FunctionCall(name, full))
        | EquationBuiltin(name, _) -> partial Set.empty (fun full -> Call(variable name, full))
        | SyntaxBuiltin row -> partial Set.empty row.Build
        | NamedBuiltin operation -> partial Set.empty (fun full -> Call(variable (operationName operation), full))
        | Function(_, target, _, _) -> partial (namesIn target) (fun full -> Call(target, full))
        | FormulaFunction(_, formula) -> Partial(Formula formula)
    | _ ->
        if Option.isNone accepted then arityError callable count
        match callable with
        | TableBuiltin(name, _) -> TableCall(name, args)
        | EquationBuiltin(name, row) -> EquationCall(name, row, args)
        | SyntaxBuiltin row -> Body(row.Build args)
        | NamedBuiltin operation -> NamedOperationCall(operation, args)
        | Function(_, _, ps, body) -> Body(substitute (List.zip ps args |> Map.ofList) body)
        | FormulaFunction(_, formula) -> FormulaCall(formula, List.exactlyOne args)

/// The names an expression's value can depend on. The walk substitutes no arguments. It reads
/// variable bindings only to recognize a stored partial of a builtin, whose remaining arguments
/// keep their roles. A user function's body names other than its parameters count at the
/// function's first visit. The walk visits functions used as call targets, list items, formula
/// operands, and applicable bare arguments.
let private dependencies (lookup: string -> Callable option) findBinding (expr: Expr) : Set<string> =
    let visitedFuns = Hashset<string>(StringComparer.OrdinalIgnoreCase)
    let unknownRoles _ = ApplicableOperand
    let rec targetRoles bound visiting name supplied =
        if Set.contains name bound then unknownRoles
        else
            match lookup name with
            | Some callable -> calleeRoles callable supplied
            | None -> bindingRoles visiting name supplied
    and bindingRoles visiting name supplied =
        if Set.contains name visiting then unknownRoles
        else
            let visiting = Set.add name visiting
            match findBinding name with
            | Some(Variable(Identifier(Symbol alias))) -> bindingRoles visiting alias supplied
            | Some body -> argumentRoles (targetRoles Set.empty visiting) supplied body
            | None -> unknownRoles
    let rec go bound expr =
        let go' = go bound
        let visit name =
            match lookup name with
            | Some(Function(_, _, ps, body)) when visitedFuns.Add name -> go (Set.ofList ps) body
            | _ -> Set.empty
        let applicable e =
            match e with
            | Variable(Identifier(Symbol s)) when not (Set.contains s bound) -> visit s
            | _ -> Set.empty
        let goApplicable e = Set.union (go' e) (applicable e)
        let goAlgebraOperand operand =
            match algebraName (written operand) with
            | Some name when not (Set.contains name bound) -> Set.add name (visit name)
            | _ -> go' operand
        match expr with
        | Variable(Identifier(Symbol s)) -> if Set.contains s bound then Set.empty else Set.singleton s
        | Differential(dx, body) -> Set.union (go' dx) (goAlgebraOperand body)
        | Simplify(_, body) -> goAlgebraOperand body
        | Call(target, args) ->
            let fromTarget =
                match target with
                | Variable(Identifier(Symbol name)) when Set.contains name bound -> Set.empty
                | Variable(Identifier(Symbol name)) ->
                    match lookup name with
                    | Some(Function _) -> visit name
                    | Some _ -> Set.empty
                    | None -> Set.singleton name
                | _ -> go' target
            let roles = argumentRoles (targetRoles bound Set.empty) (List.length args) target
            let read position argument =
                match roles position with
                | AlgebraOperand -> goAlgebraOperand argument
                | ValueOperand -> go' argument
                | ApplicableOperand -> goApplicable argument
            Set.unionMany (fromTarget :: List.mapi read args)
        | Lambda(parameters, body) -> go (Set.union bound (Set.ofList (parameterNames parameters))) body
        | Expr.List entries ->
            entries
            |> List.map (function Item(_, e, _) -> goApplicable e | Text _ -> Set.empty)
            |> Set.unionMany
        | DefineFunction(_, ps, body) -> go (Set.ofList ps) body
        | e -> subexpressions e |> List.map go' |> Set.unionMany
    go Set.empty expr

/// `name <- body` is refused when following body's names through the existing bindings leads
/// back to `name`. Gives the path, e.g. ["x"; "y"; "x"], when it does.
let findCycle (env: Env) (name: string) (body: Expr) : string list option =
    let vars = env.CurrentVars
    let deps e = dependencies (lookupName env.CurrentFun) (fun key -> HashMap.tryFind key vars) e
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
            let seconds = Expression.simplifyLite (if subtract then -quantity.Quantity else quantity.Quantity)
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
    | SimplificationLevel.Mid -> scope.Bounded "simplify full" [ value ] value (fun _ -> value.simplify level)
    | SimplificationLevel.High -> scope.Bounded "simplify fuller" [ value ] value (fun _ -> value.simplify level)
    | _ -> value.simplify level

type private BoundedBuiltin =
    { Command: string
      ShouldBound: Expression list -> bool
      Fallback: Expression list -> Expression
      Run: Threading.CancellationToken -> Expression list -> Expression }

let private isNonNegativeIntegerArg = function
    | [ Expression.Number n ] -> n.IsInteger && n.Numerator.Sign >= 0
    | _ -> false

let private evalFactorialWithCancellation token = function
    | [ Expression.Number n ] when n.IsInteger && n.Numerator.Sign >= 0 ->
        NumberProperties.factorialWithCancellation token n.Numerator |> Expression.FromInteger
    | values -> applyBuiltin "factorial" values

let private boundedBuiltins =
    [ { Command = "expand"
        ShouldBound = fun _ -> true
        Fallback = List.head
        Run = fun token values -> Algebraic.expandWithCancellation token (List.head values) }
      { Command = "factor"
        ShouldBound = fun _ -> true
        Fallback = List.head
        Run = fun _ values -> applyBuiltin "factor" values }
      { Command = "factorial"
        ShouldBound = isNonNegativeIntegerArg
        Fallback = List.head >> fun x -> Expression.Function(Fac, x)
        Run = evalFactorialWithCancellation } ]

/// Applies a builtin. The arity is checked before any bounded run, so a malformed call reports
/// its arity error under any limit. expand, factor and non-negative integer factorial run bounded.
let private applyBuiltinIn (scope: Scope) name (values: Expression list) =
    validateBuiltinArity name (List.length values)
    match boundedBuiltins |> List.tryFind (fun row -> System.String.Equals(row.Command, name, StringComparison.OrdinalIgnoreCase) && row.ShouldBound values) with
    | Some row -> scope.Bounded row.Command values (row.Fallback values) (fun token -> row.Run token values)
    | None -> applyBuiltin name values

/// A sum's closed form: the body expanded and split over its summands, the factors free of the
/// index pulled out, and each summand's sum closed by Summation.simplifySums. None when any
/// summand's sum has no closed form.
let private closedFormSum token index lo hi body =
    let sums =
        summation index lo hi (Algebraic.expandWithCancellation token body)
        |> Summation.expandSummation
        |> Structure.recursiveMap Summation.extractSumConstants
        |> Structure.recursiveMap Summation.simplifySums
    if Structure.exists Summation.isSummation sums then None else Some sums

/// sum(lo, hi, f) on scalar bounds with f's body over the index: held at an infinite bound, 0
/// when the lower bound is above the upper, then the closed form, then the written-out terms for
/// integer bounds that Expression.unrollsRange accepts. Other integer bounds are the term-limit
/// error, and symbolic bounds stay held.
let private sumValue token index lo hi body =
    let held = summation index lo hi body
    match lo, hi with
    | _ when Operators.isInfinity lo || Operators.isInfinity hi -> held
    | Expression.Number low, Expression.Number high when low > high -> 0Q
    | _ ->
        match closedFormSum token index lo hi body, lo, hi with
        // The Summation rules rebuild nodes without arithmetic, so numeric parts stay unfolded.
        | Some closed, _, _ -> Expression.simplify closed
        | None, Expression.Number low, Expression.Number high when Expression.unrollsRange low high -> Expression.simplify held
        | None, Expression.Number low, Expression.Number high ->
            failwithf "sum of %O terms exceeds the %O-term limit and has no closed form"
                (high - low + 1N).Numerator Expression.unrollTermLimit
        | None, _, _ -> held

let private requireIntegerBounds bounds =
    for bound in bounds do
        match bound with
        | Expression.Number n when not n.IsInteger -> failwith "sum bounds must be integers"
        | Approximation _ -> failwith "sum bounds must be integers"
        | _ -> ()

/// The symbol a sum or integral binds, and the body over it: the function's written parameter,
/// such as k, when that name occurs in neither the body nor the bounds, so a held result reads
/// as written, and the internal parameter otherwise. The substitution rebuilds the body in the
/// library's term order for the new name.
let private boundVariable formula (bounds: Expression list) =
    let parameter = Expression.Symbol formula.ParameterName
    match formula.SourceParameter with
    | Some name when not (List.exists (containsVar (Expression.Symbol name)) (formula.Body :: bounds)) ->
        let source = Expression.Symbol name
        source, MathNet.Symbolics.Structure.substitute parameter source formula.Body
    | _ -> parameter, formula.Body

let private unitTarget (u: UnitExpr) = u, unitExprToUnits (u.Simplify())

let private defaultDifference span format =
    let value = duration span
    let days = unitTarget knownUnits.["day"]
    match format with
    | WholeDays ->
        let count = conversionCount days value
        DateDifference(DateDifferenceDisplay.WholeDays count)
    | DayHourMinute ->
        let minutes = unitTarget knownUnits.["min"]
        let targets = [days; unitTarget knownUnits.["hr"]; minutes]
        // Durations from TimeSpan have an exact rational count in all three target units.
        match toCompoundUnits targets value with
        | [ dayCount, _; hourCount, _; minuteCount, _ ] ->
            DateDifference(DateDifferenceDisplay.DayHourMinute(dayCount, hourCount, minuteCount))
        | _ -> failwith "a duration must split into days, hours and minutes"

let private unitChoice = function
    | TemporalValue value -> TemporalExpression value
    | Difference(span, format) -> defaultDifference span format
    | value -> UnitExpression(value |> asUnitExpr "evaluation" |> evalUnitValue)

let private operator operation onScalars equationFirst equationSecond =
    { Operation = operation; OnScalars = onScalars; EquationFirst = equationFirst; EquationSecond = equationSecond }

let private addition = operator "addition" (+) (Some(fun q e -> q + e)) (Some(fun e q -> e + q))
let private subtraction = operator "subtraction" (-) (Some(fun q e -> q - e)) (Some(fun e q -> e - q))
let private multiplication = operator "multiplication" (*) (Some(fun q e -> q * e)) (Some(fun e q -> e * q))
let private division = operator "division" (/) (Some(fun q e -> q / e)) (Some(fun e q -> e / q))
let private power = operator "power" ( ** ) (Some(fun q e -> Equations.Equation.Pow(q, e))) None
let private remainder = operator "mod" modulo None None
let private logarithm = operator "log" (fun b a -> Expression.Log(b, a)) None None

/// A failure inside a trace line's item at a position. An enclosing item re-raises the exception
/// unchanged, so the position names the innermost failing item.
exception private TraceStepFailure of position: int * message: string

/// Computes a trace line's item at a position. A failure inside the item becomes the item's
/// TraceStepFailure.
let private atPosition position compute =
    try compute ()
    with Microsoft.FSharp.Core.Operators.Failure message -> raise (TraceStepFailure(position, message))

let private recordedValue (scope: Scope) evaluate position child =
    let value = atPosition position (fun () -> evaluate child)
    value |> Option.iter (choiceOf >> scope.Record position)
    value

/// A scalar value inside the unit evaluator, as a dimensionless quantity.
let private unitOfValue = function
    | Some value -> UnitValue(Units.UnitsExpr.Const(scalarOf "a calculation with units" value))
    | None -> failwith "invalid unit expression"

let private libraryFunction formula =
    MathNet.Symbolics.Utils.Fn.fxn "f" (Expression.Symbol formula.ParameterName) formula.Body

let private transformFormula transform formula =
    { formula with Body = transform (Expression.Symbol formula.ParameterName) formula.Body }

let private applyFormula formula evaluateArgument =
    if containsVar (Expression.Symbol formula.ParameterName) formula.Body then
        evaluateArgument ()
        |> Option.map (MathNet.Symbolics.Core.Fn.toFn (libraryFunction formula) >> Expression.simplifyLite)
    else Some formula.Body

/// A trace's chain of applications: the start wrapped at position 0, then each item at position
/// i applied to the chain so far and wrapped at i. A comment adds nothing and keeps its position.
let traceChain (wrap: int -> Expr -> Expr) (start: Expr) (entries: ListEntry list) : Expr =
    entries
    |> List.indexed
    |> List.fold
        (fun chain (i, entry) ->
            match entry with
            | Item(_, step, _) -> wrap (i + 1) (Call(asStep step, [ chain ]))
            | Text _ -> chain)
        (wrap 0 start)

/// The scalar evaluator. None means that the expression needs the unit evaluator, such as a
/// quantity with a unit or a date.
let rec private evalValue (scope: Scope) (expr: Expr) : Value option =
    let evaluate = evalValue scope
    let binary op a b =
        match evaluate a, evaluate b with
        | Some x, Some y -> Some(applyOperator op x y)
        | x, y ->
            rejectNonScalar op.Operation [ x; y ]
            None
    match expr with
    | Number n -> Some(Scalar n)
    | Evaluated value -> Some value
    | UnitExpr _ | Temporal _ | CalendarMonths _ -> None
    | Add(a, b) -> binary addition a b
    | Subtract(a, b) -> binary subtraction a b
    | Multiply(a, b) -> binary multiplication a b
    | Divide(a, b) -> binary division a b
    | Modulo(a, b) -> binary remainder a b
    | Power(a, b) -> binary power a b
    | Log(b, a) -> binary logarithm b a
    | Variable(Identifier(Symbol s) as v) ->
        match scope.Var s with
        | Some bound -> evaluate bound
        | None -> Some(Scalar v)
    | Variable v -> Some(Scalar v)
    | Differential(variableSlot, body) ->
        match written variableSlot with
        | Variable(Identifier(Symbol name)) -> inVariable scope "D" name Differentiation.D diff body
        | _ -> failwith "Differentiation requires a symbolic variable; differentiate before substituting a numeric argument."
    | Simplify(level, body) ->
        let simplify = simplifyIn scope level
        algebraIn scope "simplify" (transformFormula (fun _ -> simplify)) simplify body
    | FunctionCall(name, args) -> applyCallable scope (TableBuiltin(name, builtins.[name])) args |> evalApplied scope
    | Call(target, args) -> applyCall scope target args |> evalApplied scope
    | FormatFloat e -> evaluate e |> Option.map (fun v -> Scalar(Rational.round(scalarOf "float" v, sigDigits = 6)))
    | Equation(l, r) ->
        match evaluate l, evaluate r with
        | Some x, Some y -> Some(Eqn(Equations.Equation(scalarOf "an equation side" x, scalarOf "an equation side" y)))
        | x, y ->
            rejectNonScalar "an equation side" [ x; y ]
            None
    | Lambda(p, body) -> Some(Fn(p, body))
    | Expr.List entries -> Some(Listed entries)
    | Trace(start, _, steps) -> evaluate (plainChain scope start steps)
    | Recorded(position, child) -> recordedValue scope evaluate position child
    | Hold operand -> Some(holdValue scope operand)
    | ForcedUnitOutput _ | ForcedCompoundUnitOutput _ | DefineUnit _ | FormatToEnglish _ | SolveFor _
    | DefineFunction _ | Assign _ | Open _ | UnitCommand _ -> None

/// A bare algebra operand can name a user function when it has no variable binding.
and private algebraOperand (scope: Scope) operand =
    match operand with
    | Recorded(position, child) -> recordedValue scope (algebraOperand scope) position child
    | _ ->
        match algebraName operand with
        | Some name ->
            match scope.Var name with
            | Some bound -> evalValue scope bound
            | None ->
                match scope.Fun name with
                | Some([ parameter ], body) ->
                    let value = Fn(({ SymbolName = parameter; SourceName = Some parameter }, []), body)
                    scope.ConvertNamedFormula name (fun () -> formulaOf scope value)
                    |> Option.map Formula
                | Some(parameters, _) -> failwithf "%s has %d parameters; symbolic algebra needs a unary function" name parameters.Length
                | None -> evalValue scope operand
        | None -> evalValue scope operand

and private formulaOf (scope: Scope) = function
    | Formula formula -> Some formula
    | Fn((parameter, []), body) ->
        let parameterName = scope.FreshFormulaParameter ()
        let body = substitute (Map.ofList [ parameter.SymbolName, variable parameterName ]) body
        let invalidBody () = failwith "a symbolic function needs a dimensionless scalar expression as its body"
        let scalar =
            match evalValue scope body with
            | Some(Scalar value) -> value
            | Some _ -> invalidBody ()
            | None ->
                match evalUnitExpr scope body with
                | UnitValue units -> evalUnitValue units |> ignore
                | _ -> ()
                invalidBody ()
        Some
            { ParameterName = parameterName
              Body = scalar
              SourceParameter = parameter.SourceName }
    | Fn((_, remaining), _) ->
        failwithf "the function has %d parameters; symbolic algebra needs a unary function" (remaining.Length + 1)
    | _ -> None

and private algebraIn (scope: Scope) operation transformFormula transformExpression operand =
    algebraOperand scope operand
    |> Option.map (fun value ->
        match formulaOf scope value with
        | Some formula -> Formula(transformFormula formula)
        | None -> perSide operation transformExpression value)

/// D or the indefinite integral in a named variable, which must have no binding. On a function,
/// the operation acts on the body in the function's own parameter when the name is that
/// parameter as written, and in the named free symbol otherwise. `onFunction` and
/// `onExpression` take the variable first.
and private inVariable (scope: Scope) operation name onFunction onExpression operand =
    requireFree scope name
    let named = Expression.Symbol name
    let onFormula formula =
        let variable parameter = if formula.SourceParameter = Some name then parameter else named
        transformFormula (fun parameter -> onFunction (variable parameter)) formula
    algebraIn scope operation onFormula (onExpression named) operand

/// The formula of a sum's or a definite integral's function operand.
and private functionOperand (scope: Scope) requirement operand =
    algebraOperand scope operand
    |> Option.bind (formulaOf scope)
    |> Option.defaultWith (fun () -> failwith requirement)

/// The scalar values of two bounds, or None when a bound needs the unit evaluator.
and private boundsIn (scope: Scope) operation lo hi =
    match evalValue scope lo, evalValue scope hi with
    | Some low, Some high -> Some(scalarOf operation low, scalarOf operation high)
    | low, high ->
        rejectNonScalar operation [ low; high ]
        None

and private sumIn (scope: Scope) lo hi operand =
    let formula = functionOperand scope "sum needs a function of the index, such as k -> k^2" operand
    requireIntegerBounds [ lo; hi ]
    let index, body = boundVariable formula [ lo; hi ]
    let held = summation index lo hi body
    scope.Bounded "sum" [ held ] held (fun token -> sumValue token index lo hi body)

and private definiteIntegralIn (scope: Scope) a b operand =
    let formula =
        functionOperand scope "integrate needs a function of the integration variable, such as x -> x^2" operand
    let variable, body = boundVariable formula [ a; b ]
    let held = defintegral variable a b body
    scope.Bounded "integrate" [ held ] held (fun _ -> Integration.evalDefiniteIntegral held)

/// The integral of an expression, with its unintegrated parts held. The integrator runs bounded,
/// because it expands polynomial powers.
and private indefiniteIntegralIn (scope: Scope) variable expression =
    let held = integral variable expression
    scope.Bounded "integrate" [ held ] held (fun _ -> Integration.evalIntegral held)

/// Resolves a call target by commitment 5, reading the target through `written`. A name is a
/// builtin or a user function, and any other target, a variable included, must evaluate to a
/// function value.
and private resolve (scope: Scope) (target: Expr) : Callable =
    let name =
        match written target with
        | Variable(Identifier(Symbol name)) -> Some name
        | _ -> None
    match name |> Option.bind (lookupName scope.Fun) with
    | Some callable -> callable
    | None ->
        let notAFunction shown = failwithf "%s is not a function, so it cannot be applied" shown
        match evalValue scope target with
        | Some(Fn(parameters, body)) ->
            Function(defaultArg name "the function", Lambda(parameters, body), parameterNames parameters, body)
        | Some(Formula formula) -> FormulaFunction(defaultArg name "the function", formula)
        | Some value -> notAFunction (printValue value)
        | None -> notAFunction ((unitChoice (evalUnitExpr scope target)).PrettyPrint())

and private applyCall scope target args = applyCallable scope (resolve scope target) args

and private evalApplied (scope: Scope) = function
    | Body body -> evalValue scope body
    | TableCall(name, args) -> invokeTable scope name args
    | EquationCall(name, row, args) -> invokeEquation scope name row args
    | NamedOperationCall(NamedOperation.Compose, [ outer; inner ]) ->
        let read = functionOperand scope "compose needs two unary functions"
        let outer = read outer
        let inner = read inner
        match MathNet.Symbolics.Core.Fn.composeO1 (libraryFunction outer) (libraryFunction inner) with
        | IsFunctionExpr(Identifier(Symbol _), Identifier(Symbol parameterName), body) ->
            Some(Formula { inner with ParameterName = parameterName; Body = body })
        | _ -> failwith "compose returned a function without one symbolic parameter"
    | NamedOperationCall(NamedOperation.Sum, [ lo; hi; operand ]) ->
        boundsIn scope "sum" lo hi |> Option.map (fun (lo, hi) -> Scalar(sumIn scope lo hi operand))
    | NamedOperationCall(NamedOperation.Integrate, [ variableSlot; operand ]) ->
        match written variableSlot with
        | Variable(Identifier(Symbol name)) ->
            let integrate variable = indefiniteIntegralIn scope variable
            inVariable scope "integrate" name integrate integrate operand
        | _ -> failwith "integrate expects the integration variable first: integrate(x, expression)"
    | NamedOperationCall(NamedOperation.Integrate, [ a; b; operand ]) ->
        boundsIn scope "integrate" a b |> Option.map (fun (a, b) -> Scalar(definiteIntegralIn scope a b operand))
    | NamedOperationCall(NamedOperation.Map, [ target; list ]) ->
        let callback, entries = listOperands scope "map" 1 target list
        entries
        |> List.mapi (fun position entry ->
            match entry with
            | Item(_, expr, label) ->
                let result = applyListItem scope "map" (position + 1) callback [ expr ]
                Item("", Evaluated result, label)
            | Text _ -> entry)
        |> Listed
        |> Some
    | NamedOperationCall(NamedOperation.Fold, [ target; seed; list ]) ->
        let callback, entries = listOperands scope "fold" 2 target list
        let initial = listResult "fold seed" (evalValue scope seed)
        let rec combine position accumulator = function
            | Item(_, expr, _) :: rest ->
                let result = applyListItem scope "fold" position callback [ Evaluated accumulator; expr ]
                combine (position + 1) result rest
            | Text _ :: rest -> combine (position + 1) accumulator rest
            | [] -> accumulator
        Some(combine 1 initial entries)
    | NamedOperationCall(operation, args) ->
        failwithf "%s received %d arguments, which applyCallable rules out" (operationName operation) args.Length
    | FormulaCall(formula, argument) ->
        let evaluate () = evalValue scope argument |> Option.map (scalarOf "a symbolic function")
        applyFormula formula evaluate |> Option.map Scalar
    | Partial value -> Some value

/// Resolve and check the callback before computing the list or seed.
and private listOperands (scope: Scope) name count target list =
    let callback = resolve scope target
    if not (acceptsCount callback count) then
        let arguments = if count = 1 then "argument" else "arguments"
        failwithf "%s needs a function callable with %d %s" name count arguments
    match evalValue scope list with
    | Some(Listed entries) -> callback, entries
    | _ -> failwithf "%s needs a list as its last argument" name

and private listResult context = function
    | Some value -> value
    | None -> failwithf "%s cannot return a unit-bearing, date or statement result" context

and private applyListItem (scope: Scope) name position callback args =
    try applyCallable scope callback args |> evalApplied scope |> listResult "the callback"
    with Microsoft.FSharp.Core.Operators.Failure message ->
        failwithf "%s entry %d: %s" name position message

/// A table builtin computes its arguments, then applies. An equation as the first argument
/// applies the builtin to each side.
and private invokeTable (scope: Scope) name args =
    let values = List.map (evalValue scope) args
    match values with
    | [ Some(Formula formula) ] when String.Equals(name, "eval", StringComparison.OrdinalIgnoreCase) ->
        Some(Formula(transformFormula (fun _ -> Differentiation.Dx) formula))
    | _ ->
        rejectNonScalar name values
        if List.exists Option.isNone values then None
        else
            match List.choose id values with
            | first :: rest ->
                let rest = List.map (scalarOf name) rest
                Some(perSide name (fun value -> applyBuiltinIn scope name (value :: rest)) first)
            | [] -> Some(Scalar(applyBuiltinIn scope name []))

/// An equation builtin applies the functions that its leading arguments name to the sides of the
/// equation that its last argument gives.
and private invokeEquation (scope: Scope) name (row: EquationRow) args =
    let applyTo f side =
        match evalValue scope (Call(f, [ Number side ])) with
        | Some value -> scalarOf name value
        | None -> failwithf "%s: unit-bearing results are not supported" name
    match evalValue scope (List.last args) with
    | Some(Eqn q) -> Some(row.Run (List.truncate (row.Count - 1) args |> List.map applyTo) q)
    | Some(Listed _) -> failwith listConsumers
    | _ when row.Count = 1 -> failwithf "%s requires an equation argument" name
    | _ -> failwithf "%s requires an equation as its last argument" name

and private stepsOf (scope: Scope) steps =
    match evalValue scope steps with
    | Some(Listed entries) -> entries
    | _ -> failwith "trace needs a list of steps, such as [expand; simplify]"

/// A trace outside a trace line: its plain chain of applications, with nothing recorded.
and private plainChain (scope: Scope) start steps = traceChain (fun _ e -> e) start (stepsOf scope steps)

/// hold descends through the arithmetic operators and equations, reading each node through
/// `written`. It holds each number and each bound name's value, and every other form's value
/// whole. Unbound names stay symbols.
and private holdValue (scope: Scope) (operand: Expr) : Value =
    let holdWhole = function
        | Some(Fn _ | Formula _) -> failwith "hold needs an expression or an equation, not a function"
        | Some value -> perSide "hold" hold value
        | None -> failwith "hold cannot hold a quantity with a unit or a date"
    let rec held node =
        match written node with
        | Add(a, b) -> applyOperator addition (held a) (held b)
        | Subtract(a, b) -> applyOperator subtraction (held a) (held b)
        | Multiply(a, b) -> applyOperator multiplication (held a) (held b)
        | Divide(a, b) -> applyOperator division (held a) (held b)
        | Power(a, b) -> applyOperator power (held a) (held b)
        | Equation(l, r) -> Eqn(Equations.Equation(scalarOf "hold" (held l), scalarOf "hold" (held r)))
        | Number n -> Scalar(hold n)
        | Variable(Identifier(Symbol s) as v) when (scope.Var s).IsNone -> Scalar v
        | UnitExpr _ | Temporal _ | CalendarMonths _ -> holdWhole None
        | _ -> holdWhole (evalValue scope node)
    held operand

and private evalUnitExpr (scope: Scope) (expr: Expr) : UnitEvaluation =
    let evaluate e = evalUnitExpr scope e
    let inUnits operation e = evaluate e |> asUnitExpr operation
    match expr with
    | Number n -> UnitValue(Units.UnitsExpr.Const n)
    | Evaluated value -> unitOfValue (Some value)
    | Temporal literal -> TemporalValue(temporalLiteral scope literal)
    | CalendarMonths(months, coefficient, unit) -> CalendarSpan(months, coefficient * unitLiteralValue unit)
    | UnitExpr(e, unit) ->
        match written e with
        | Number(Expression.Number _ as n) -> UnitValue(Units.UnitsExpr.Val(n * unitLiteralValue unit))
        | _ -> UnitValue(Units.UnitsExpr.Mul(inUnits "unit attachment" e, Units.UnitsExpr.Val(unitLiteralValue unit)))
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
        | None -> UnitValue(Units.UnitsExpr.Var s)
    | Variable v -> UnitValue(Units.UnitsExpr.Const v)
    | Simplify(level, body) ->
        let value = inUnits "simplify" body |> evalUnitValue
        if value.Unit = 1Q then UnitValue(Units.UnitsExpr.Const(simplifyIn scope level value.Quantity))
        else failwith "simplify: unit-bearing arguments are not supported"
    | FunctionCall(name, args) -> applyCallable scope (TableBuiltin(name, builtins.[name])) args |> unitApplied scope
    | Call(target, args) -> applyCall scope target args |> unitApplied scope
    | Trace(start, _, steps) -> evaluate (plainChain scope start steps)
    | Recorded(position, child) -> atPosition position (fun () -> evaluate child)
    | Hold operand -> unitOfValue (Some(holdValue scope operand))
    | Lambda _ | Expr.List _ -> unitOfValue (evalValue scope expr)
    | FormatFloat _ | FormatToEnglish _ ->
        failwith "format not valid in unit expression context"
    | _ -> failwith "invalid unit expression"

/// A completed call in the unit evaluator.
and private unitApplied (scope: Scope) = function
    | Body body -> evalUnitExpr scope body
    | TableCall(name, args) -> unitBuiltin scope name args
    | FormulaCall(formula, argument) ->
        let parameter = Expression.Symbol formula.ParameterName
        if containsVar parameter formula.Body then
            let value = evalUnitExpr scope argument |> asUnitExpr "a symbolic function" |> evalUnitValue
            UnitValue(Units.UnitsExpr.Val(Units.replace [ parameter, value ] formula.Body))
        else
            UnitValue(Units.UnitsExpr.Const formula.Body)
    // A sum or integral takes dimensionless bounds and expressions only. Each one becomes its
    // amount, and the scalar evaluator computes the call.
    | NamedOperationCall((NamedOperation.Sum | NamedOperation.Integrate) as operation, args) ->
        let name = operationName operation
        let amount arg =
            let value = evalUnitExpr scope arg |> asUnitExpr name |> evalUnitValue
            if value.Unit = 1Q then Number value.Quantity
            else failwithf "%s: unit-bearing arguments are not supported" name
        let scalarSlots = match args with [ _; _ ] -> [ 1 ] | _ -> [ 0; 1 ]
        let args = args |> List.mapi (fun i arg -> if List.contains i scalarSlots then amount arg else arg)
        unitOfValue (evalApplied scope (NamedOperationCall(operation, args)))
    | applied -> unitOfValue (evalApplied scope applied)

and private unitBuiltin (scope: Scope) name args =
    let values = args |> List.map (fun e -> evalUnitExpr scope e |> asUnitExpr name |> evalUnitValue)
    match name.ToLowerInvariant(), values with
    | "round", [ value ] -> UnitValue(Units.UnitsExpr.Val(Units.Units.Round(0, value)))
    | "round", [ value; precision ] ->
        match precision.Unit, Expression.simplifyLite precision.Quantity with
        | dimension, Expression.Number n when dimension = 1Q && n.IsInteger && n >= 0N && n <= 15N ->
            UnitValue(Units.UnitsExpr.Val(Units.Units.Round(int n.Numerator, value)))
        | _ -> failwith "round: the precision must be a dimensionless integer from 0 to 15"
    | "sqrt", [ value ] when value.Unit <> 1Q -> UnitValue(Units.UnitsExpr.Val(Units.Units.Sqrt value))
    | _, values when values |> List.forall (fun value -> value.Unit = 1Q) ->
        values |> List.map (fun value -> value.Quantity) |> applyBuiltinIn scope name |> Units.UnitsExpr.Const |> UnitValue
    | _ -> failwithf "%s: unit-bearing arguments are not supported" name

let evalExpr (scope: Scope) e =
    match evalValue scope e with
    | Some(Scalar value) -> Some value
    | _ -> None

let private unitOutcome (scope: Scope) e = unitChoice (evalUnitExpr scope e)

let private engPrecision precisionOpt =
    let p = defaultArg precisionOpt 0
    if p < 0 || p > 15 then failwith "eng: the precision must be an integer from 0 to 15"
    p

let private englishCoefficient precision (value: Expression) =
    match Rational.tryToEnglish precision value with
    | Some phrase -> FormattedCoefficient.English(value, phrase)
    | None -> failwith "eng requires a finite numeric value"

let private roundedCoefficient coefficient =
    FormattedCoefficient.Rounded(Rational.round(coefficient, sigDigits = 6))

/// A statement's result from the scalar evaluator, or, for a statement that needs the unit
/// evaluator, the unit evaluator's computation of the statement. A trace line shows its steps
/// only for a Computed result, because the unit evaluator records no items.
type private Statement =
    | Computed of ExpressionChoice
    | NeedsUnits of (unit -> ExpressionChoice)

let rec private statementOf (scope: Scope) (expr: Expr) : Statement =
    let inUnits operation e = evalUnitExpr scope e |> asUnitExpr operation
    let convertToUnit e targetExpr =
        let _, target = unitTarget targetExpr
        let value = inUnits "unit conversion" e |> evalUnitValue |> applyCurrencyFriction [target]
        conversionCount (targetExpr, target) value, target
    let formatUnit modifier prepareCoefficient e =
        let count, notation =
            match written e with
            | ForcedUnitOutput(inner, targetExpr) ->
                let count, _ = convertToUnit inner targetExpr
                let basis = unitExprToBasis (targetExpr.Simplify())
                count, Units.QuantityNotation.Display basis.Notation
            | ForcedCompoundUnitOutput _ ->
                failwithf "%s cannot format a compound unit conversion" modifier
            | _ -> inUnits modifier e |> evalUnitValue |> Units.quantityDisplayParts
        match prepareCoefficient count, notation with
        | FormattedCoefficient.Rounded shown, Units.QuantityNotation.Display Units.UnitDisplay.One ->
            PureExpression shown
        | coefficient, notation -> FormattedQuantity(coefficient, notation)
    let ofValue needsUnits = function
        | Some value -> Computed(choiceOf value)
        | None -> NeedsUnits needsUnits
    // A completed call's body is a statement, so a function whose body solves still solves.
    let ofApplied = function
        | Body body -> statementOf scope body
        | applied -> evalApplied scope applied |> ofValue (fun () -> unitChoice (unitApplied scope applied))
    let ofExpression expr = evalValue scope expr |> ofValue (fun () -> unitOutcome scope expr)
    match expr with
    | DefineFunction(name, _, _) -> Computed(EvaluationError(sprintf "%s can only be defined at the start of a line" name))
    | Assign(name, _) -> Computed(EvaluationError(sprintf "%s can only be assigned at the start of a line" name))
    | Open _ -> Computed(EvaluationError "open can only be used at the start of a line")
    | UnitCommand _ -> Computed(EvaluationError "undef and list can only be used at the start of a line")
    | FunctionCall(name, args) -> applyCallable scope (TableBuiltin(name, builtins.[name])) args |> ofApplied
    | Call(target, args) -> applyCall scope target args |> ofApplied
    // A binding and a trace's plain chain are statements, so reading a variable bound to a solve,
    // or to a trace whose final step solves, still solves.
    | Variable(Identifier(Symbol name)) ->
        match scope.Var name with
        | Some bound -> statementOf scope bound
        | None -> ofExpression expr
    | Trace(start, _, steps) -> statementOf scope (plainChain scope start steps)
    // A trace line's item computed as a statement, such as a final step whose body solves.
    | Recorded(position, child) ->
        let failOnError = function
            | EvaluationError message -> raise (TraceStepFailure(position, message))
            | result -> result
        match atPosition position (fun () -> statementOf scope child) with
        | Computed result ->
            let result = failOnError result
            scope.Record position result
            Computed result
        | NeedsUnits run -> NeedsUnits(fun () -> failOnError (atPosition position run))
    | DefineUnit _ -> Computed NoExpression
    | ForcedUnitOutput(e, u) ->
        NeedsUnits(fun () ->
            let count, target = convertToUnit e u
            ForcedUnitExpression(count, u, target))
    | ForcedCompoundUnitOutput(e, us) ->
        NeedsUnits(fun () ->
            let targets = us |> List.map unitTarget
            let value = inUnits "unit conversion" e |> evalUnitValue |> applyCurrencyFriction (targets |> List.map snd)
            ForcedUnitCompoundExpr(toCompoundUnits targets value))
    | FormatFloat e ->
        match evalValue scope e with
        | Some v -> Computed(PureExpression(Rational.round(scalarOf "float" v, sigDigits = 6)))
        | None -> NeedsUnits(fun () -> formatUnit "float" roundedCoefficient e)
    | FormatToEnglish(e, precisionOpt) ->
        let precision = engPrecision precisionOpt
        match evalValue scope e with
        | Some v ->
            let coefficient = englishCoefficient precision (scalarOf "eng" v)
            Computed(FormattedQuantity(coefficient, Units.QuantityNotation.Display Units.UnitDisplay.One))
        | None -> NeedsUnits(fun () -> formatUnit "eng" (englishCoefficient precision) e)
    | SolveFor(domain, target, equation) ->
        match written target, written equation with
        | Variable(Identifier(Symbol name) as t), Equation(eql, eqr) ->
            let symbolicScope =
                { scope with Var = fun s -> if s = name then None else scope.Var s }
            let solve = function
                | EquationExpression solved ->
                    match Solving.solveForChecked domain t solved with
                    | Result.Ok branches -> SolveResultExpression(domain, t, solved, branches)
                    | Result.Error message -> EvaluationError message
                | _ -> EvaluationError "Solving requires a scalar target and a scalar equation."
            match statementOf symbolicScope (Equation(eql, eqr)) with
            | Computed equation -> Computed(solve equation)
            | NeedsUnits inUnits -> NeedsUnits(inUnits >> solve)
        | _ -> Computed(EvaluationError "Solving requires a symbolic target and an equation.")
    | _ -> ofExpression expr

let evalStatement (scope: Scope) (expr: Expr) : ExpressionChoice =
    match statementOf scope expr with
    | Computed result -> result
    | NeedsUnits inUnits -> inUnits ()

/// Lookups for one computation, and the notes it produced. Reading the maps through the token
/// registers them as dependencies of the adaptive value being computed, so it re-runs when they
/// change. The scalar and unit passes over a line share one scope, and its memo runs each bounded
/// command on each input once. The memo and the notes change only on the evaluating thread,
/// after the session's lane returns, so an abandoned call never touches them.
let private scopeOf (env: Env) now (token: AdaptiveToken) : Scope * (unit -> TimeLimitNote list) =
    let memo = Collections.Generic.Dictionary<string * Expression list, Expression>(HashIdentity.Structural)
    let notes = ResizeArray<TimeLimitNote>()
    // A conversion can contain another conversion. Each sample has its own name so the
    // inner formula cannot bind the outer sample. The prefix is outside the user grammar.
    let mutable sampleCount = 0
    let freshFormulaParameter () =
        sampleCount <- sampleCount + 1
        sprintf "_formula%d" sampleCount
    let convertingFunctions = Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)
    let convertNamedFormula name convert =
        if not (convertingFunctions.Add name) then failwithf "circular evaluation through function %s" name
        try convert ()
        finally convertingFunctions.Remove name |> ignore
    let bounded command (inputs: Expression list) fallback f =
        let key = command, inputs
        match memo.TryGetValue key with
        | true, value -> value
        | _ ->
            let value =
                match env.TryRunBounded f with
                | Some(Completed value) -> value
                | Some TimedOut ->
                    notes.Add(ReachedLimit(command, env.Limit))
                    fallback
                | None ->
                    notes.Add(LaneOccupied command)
                    fallback
            memo.[key] <- value
            value
    { Var = fun name -> (env.Var name).GetValue token
      Fun = fun name -> (env.Fun name).GetValue token
      Now = now
      Zone = env.Zone
      FreshFormulaParameter = freshFormulaParameter
      ConvertNamedFormula = convertNamedFormula
      Bounded = bounded
      Record = fun _ _ -> () },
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
        | e -> subexpressions e |> List.map go |> Set.unionMany
    go expr

/// A trace line observes the plain calculation on the evaluating thread.
let private traceLine (scope: Scope) start startText steps : LineTrace option * ExpressionChoice =
    let entries = stepsOf scope steps
    let record = Collections.Generic.Dictionary<int, ExpressionChoice>()
    let recording = { scope with Record = fun position result -> record.[position] <- result }
    let chain = traceChain (fun position e -> Recorded(position, e)) start entries
    let trace failedAt observation =
        Some { StartText = startText; Entries = entries; FailedAt = failedAt; Observation = observation }
    let scalarTrace failedAt =
        let values =
            seq {
                for KeyValue(position, value) in record do
                    if failedAt |> Option.forall (fun failed -> position < failed) then
                        yield position, value
            }
            |> Map.ofSeq
        trace failedAt (TraceObservation.ScalarSteps values)
    let failure position message =
        let item = if position = 0 then "trace start" else sprintf "trace step %d" position
        EvaluationError(sprintf "%s: %s" item message)
    match (try Ok(statementOf recording chain) with TraceStepFailure(position, message) -> Error(position, message)) with
    | Ok(Computed result) -> scalarTrace None, result
    | Error(position, message) -> scalarTrace (Some position), failure position message
    | Ok(NeedsUnits inUnits) ->
        try trace None TraceObservation.UnitOrDatePass, inUnits ()
        with TraceStepFailure(position, message) ->
            trace (Some position) TraceObservation.UnitOrDatePass, failure position message

/// Evaluates a parsed line against `env`. Definitions, assignments and custom units update
/// `env` at once; every other line, and the value shown for an assignment, is a live result
/// that changes when a binding it read changes. Errors raised with failwith, such as a built-in
/// called with the wrong number of arguments, come back as an EvaluationError instead of an
/// exception. Each result comes with the time-limit notes from its evaluation.
/// ReachedLimit reports when a simplify returns its input at the session's time limit.
/// A trace expression or an assignment of a trace also provides the structured trace.
let evalLine (env: Env) (e: Expr) : aval<LineOutcome> =
    let outcome trace result notes = { Trace = trace; Result = result; TimeLimitNotes = notes }
    let constant result = AVal.constant (outcome None result [])
    try
        let live (compute: Scope -> LineTrace option * ExpressionChoice) =
            AVal.custom (fun token ->
                match (try Ok(scopeOf env (env.ReadClock()) token)
                       with Microsoft.FSharp.Core.Operators.Failure msg -> Error msg) with
                | Error msg -> outcome None (EvaluationError msg) []
                | Ok(scope, notes) ->
                    let trace, result =
                        try compute scope
                        with Microsoft.FSharp.Core.Operators.Failure msg -> None, EvaluationError msg
                    outcome trace result (notes ()))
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
                live (fun scope ->
                    match scope.Var name with
                    | Some(Trace(start, startText, steps)) -> traceLine scope start startText steps
                    | _ -> None, evalStatement scope (variable name))
        | Open name ->
            if env.Unassign name then constant (String(sprintf "opened %s" name))
            else constant (String(sprintf "%s has no value to remove" name))
        | UnitCommand(RemoveUnit name) ->
            constant (String(if env.RemoveCustomUnit name then sprintf "removed %s" name else sprintf "%s is not a custom unit" name))
        | UnitCommand ClearUnits ->
            let removed = env.ClearCustomUnits()
            constant (String(if removed = 0 then "no custom units to remove" else sprintf "removed %d custom units" removed))
        | UnitCommand ListUnits ->
            let names = env.CurrentCustomUnits |> Seq.sort |> Seq.toList
            constant (String(if names.IsEmpty then "no custom units" else String.concat ", " names))
        | Trace(start, startText, steps) -> live (fun scope -> traceLine scope start startText steps)
        | e -> live (fun scope -> None, evalStatement scope e)
    with Microsoft.FSharp.Core.Operators.Failure msg -> constant (EvaluationError msg)

/// The live result and its notes, without a trace line's block.
let evalLiveWithNotes (env: Env) (e: Expr) : aval<ExpressionChoice * string list> =
    evalLine env e |> AVal.map (fun line -> line.Result, line.Notes)

/// The live result without its notes.
let evalLive (env: Env) (e: Expr) : aval<ExpressionChoice> = evalLiveWithNotes env e |> AVal.map fst

/// One-shot evaluation for a REPL: the live result, forced once.
let eval (env: Env) e = evalLive env e |> AVal.force
