module SimpleSymbolics.MathLang.Types

open System
open System.Collections.Generic
open MathNet.Symbolics
open FSharp.Data.Adaptive

type PhysicsUnits =
    | Mass
    | Length
    | Time
    | Force
    | Energy
    | Power
    | Volume
    | Information
    | Computation
    | ComputationRate
    | Temperature
    | ElectricCurrent
    | Charge
    | Voltage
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
    | Flop
    | K
    | A
    | Unitless
    | Custom of string 
    | UnavailableCurrency of string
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
        | Flop -> "flop"
        | K -> "K"
        | A -> "A"
        | Unitless -> "unitless"
        | Custom s -> s
        | UnavailableCurrency code -> code.ToLowerInvariant()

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

[<RequireQualifiedAccess>]
type TemporalDate =
    | Date of DateOnly
    | MonthDay of month: int * day: int
    | Today
    | Tomorrow

[<RequireQualifiedAccess>]
type TemporalLiteral =
    | Date of TemporalDate
    | Time of TimeOnly
    | DateTime of TemporalDate * TimeOnly
    | Now
    | Instant of DateTimeOffset

/// The current binding symbol and the parameter name as written by the user.
type LambdaParameter =
    { SymbolName: string
      SourceName: string option }

/// A symbolic function's parameter, body and written parameter name, when it has one.
type SymbolicFormula =
    internal
        { ParameterName: string
          Body: Expression
          SourceParameter: string option }

type Expr = 
    | Number of Expression
    | Temporal of TemporalLiteral
    | CalendarMonths of months: bigint * coefficient: Expression * unit: UnitExpr
    | UnitExpr of Expr * UnitExpr
    | ForcedUnitOutput of Expr * UnitExpr
    | ForcedCompoundUnitOutput of Expr * UnitExpr list 
    | DefineUnit of string
    | Add of Expr * Expr
    | Subtract of Expr * Expr
    | Variable of Expression
    | Multiply of Expr * Expr
    | Divide of Expr * Expr
    | Modulo of Expr * Expr
    | Power of Expr * Expr
    | FunctionCall of string * Expr list
    | Simplify of MathNet.Symbolics.Core.SimplificationLevel * Expr
    | Log of Expr * Expr
    | FormatFloat of Expr
    | SolveFor of Solving.ScalarDomain * Expr * Expr
    | Differential of Expr * Expr 
    | Equation of Expr * Expr        
    | FormatToEnglish of Expr * int option 
    | DefineFunction of string * string list * Expr
    /// A call whose target is a name outside the builtin table (`Variable name`), a lambda, or
    /// any expression whose value is a function, such as the inner call of a pipe.
    | Call of target: Expr * args: Expr list
    | Assign of string * Expr
    /// `name -> body` or `(first, second) -> body`, a function with at least one parameter.
    | Lambda of parameters: (LambdaParameter * LambdaParameter list) * body: Expr
    /// `[a; b, "label"; "comment"]`, kept as written until a consumer reads an entry.
    | List of ListEntry list
    /// `trace start list`. The steps give a list: a List node or a name bound to one.
    | Trace of start: Expr * startText: string * steps: Expr
    /// An item of a trace line's chain, wrapped by the evaluator. The parser never builds it.
    | Recorded of position: int * Expr
    /// A computed value passed to an ordinary call without evaluating its source again.
    | Evaluated of Value
    | Hold of Expr
    /// `open x` removes the assignment of x.
    | Open of string
    /// `undef unit w`, `undef units` and `list units` act on the custom units.
    | UnitCommand of UnitCommand

/// An operation on the registry of custom units.
and UnitCommand =
    | RemoveUnit of string
    | ClearUnits
    | ListUnits

/// A list entry: an expression or section with its written text and optional label, or a comment.
and ListEntry =
    | Item of written: string * Expr * label: string option
    | Text of string

/// What the scalar evaluator computes. A list can hold written entries and computed values.
and Value =
    | Scalar of Expression
    | Eqn of Equations.Equation
    | Fn of parameters: (LambdaParameter * LambdaParameter list) * body: Expr
    | Formula of SymbolicFormula
    | Listed of ListEntry list

/// The direct subexpressions of a node, including a call's target and a list's items.
let subexpressions =
    function
    | Number _ | Temporal _ | CalendarMonths _ | DefineUnit _ | Variable _ | Open _ | UnitCommand _ | Evaluated _ -> []
    | UnitExpr(e, _) | ForcedUnitOutput(e, _) | ForcedCompoundUnitOutput(e, _) | Simplify(_, e)
    | FormatFloat e | FormatToEnglish(e, _) | DefineFunction(_, _, e) | Assign(_, e)
    | Lambda(_, e) | Recorded(_, e) | Hold e -> [ e ]
    | Add(a, b) | Subtract(a, b) | Multiply(a, b) | Divide(a, b) | Modulo(a, b) | Power(a, b)
    | Log(a, b) | SolveFor(_, a, b) | Differential(a, b) | Equation(a, b) | Trace(a, _, b) -> [ a; b ]
    | FunctionCall(_, args) -> args
    | Call(target, args) -> target :: args
    | Expr.List entries -> entries |> List.choose (function Item(_, e, _) -> Some e | Text _ -> None)

/// Rebuilds a node with f applied to each direct subexpression. A function definition's body
/// belongs to the definition and stays as it is.
let mapChildren (f: Expr -> Expr) expr =
    match expr with
    | Variable _ | Number _ | Temporal _ | CalendarMonths _ | DefineUnit _ | Open _ | UnitCommand _
    | DefineFunction _ | Evaluated _ -> expr
    | UnitExpr(e, u) -> UnitExpr(f e, u)
    | ForcedUnitOutput(e, u) -> ForcedUnitOutput(f e, u)
    | ForcedCompoundUnitOutput(e, us) -> ForcedCompoundUnitOutput(f e, us)
    | Add(a, b) -> Add(f a, f b)
    | Subtract(a, b) -> Subtract(f a, f b)
    | Multiply(a, b) -> Multiply(f a, f b)
    | Divide(a, b) -> Divide(f a, f b)
    | Modulo(a, b) -> Modulo(f a, f b)
    | Power(a, b) -> Power(f a, f b)
    | FunctionCall(name, args) -> FunctionCall(name, List.map f args)
    | Simplify(level, body) -> Simplify(level, f body)
    | Log(b, a) -> Log(f b, f a)
    | FormatFloat e -> FormatFloat(f e)
    | FormatToEnglish(e, n) -> FormatToEnglish(f e, n)
    | Equation(l, r) -> Equation(f l, f r)
    | SolveFor(domain, t, e) -> SolveFor(domain, f t, f e)
    | Differential(a, b) -> Differential(f a, f b)
    | Call(target, args) -> Call(f target, List.map f args)
    | Assign(name, body) -> Assign(name, f body)
    | Lambda(p, body) -> Lambda(p, f body)
    | Expr.List entries ->
        entries
        |> List.map (function Item(text, e, label) -> Item(text, f e, label) | comment -> comment)
        |> Expr.List
    | Trace(start, startText, steps) -> Trace(f start, startText, f steps)
    | Recorded(position, e) -> Recorded(position, f e)
    | Hold e -> Hold(f e)

/// Builtin names outside the builtin table: the evaluator implements them, and the parser
/// reserves them, so no user function can take one of these names. Names are case-insensitive.
let namedBuiltinNames =
    set [ "D"; "simplify"; "compose"; "sum"; "integrate"; "map"; "fold"; "hold"; "applyToLeft"; "applyToRight"; "swap"; "eqLeft"; "eqRight" ]
    |> Set.map (fun name -> name.ToLowerInvariant())

/// A built-in function: the range of argument counts it accepts, and its implementation.
type Builtin =
    { MinArgs: int
      MaxArgs: int
      Apply: Expression list -> Expression }

/// Everything a document has defined: variables, functions and custom units. Bindings are
/// stored unevaluated and looked up when a result is computed, so a result that mentions `x`
/// depends on whatever `x <- ...` currently says. The collections are adaptive, and each name
/// gets one cached adaptive lookup, so a result built by `evalLive` depends only on the names
/// it read and re-runs when one of them changes. Function names are case-insensitive.
type Env private (
    vars: cmap<string, Expr>,
    funs: cmap<string, string list * Expr>,
    units: cset<string>,
    clock: unit -> DateTimeOffset,
    zone: TimeZoneInfo,
    limit: TimeSpan) =
    let lane = TimeLimit.Lane()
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
    /// A session whose simplify, expand and factor commands each wait at most `limit` for their
    /// result. The limit's range is checked here, so a bad limit fails when the session is created.
    static member Create(clock: unit -> DateTimeOffset, zone: TimeZoneInfo, limit: TimeSpan) =
        TimeLimit.checkLimit limit
        let env = Env(cmap (), cmap (), cset (), clock, zone, limit)
        env.Assign("pi", Number MathNet.Symbolics.Utils.Constants.pi)
        env

    static member Create(clock: unit -> DateTimeOffset, zone: TimeZoneInfo) =
        Env.Create(clock, zone, TimeSpan.FromSeconds 1.)

    static member Create() =
        Env.Create((fun () -> DateTimeOffset.UtcNow), TimeZoneInfo.Local)

    member _.ReadClock() = TimeZoneInfo.ConvertTime(clock (), zone)
    member _.Zone = zone

    member internal _.Limit = limit
    /// Runs f in the session's lane under the session's limit, so a session has at most one
    /// abandoned call, and the lane refuses work while that call runs.
    member internal _.TryRunBounded(f: Threading.CancellationToken -> Expression) =
        lane.TryRunCancellable(limit, f)

    member _.Var(name: string) : aval<Expr option> = cached varLookups name (fun k -> AMap.tryFind k vars)
    member _.Fun(name: string) : aval<(string list * Expr) option> =
        cached funLookups (name.ToLowerInvariant()) (fun k -> AMap.tryFind k funs)
    member _.IsCustomUnit(name: string) : aval<bool> = cached unitLookups name (fun k -> ASet.contains k units)

    /// Snapshots, for work that must not register dependencies (the cycle check, seeding a parse).
    member _.CurrentVars = AMap.force vars
    member _.CurrentFun(name: string) = HashMap.tryFind (name.ToLowerInvariant()) (AMap.force funs)
    member _.CurrentCustomUnits = ASet.force units

    member _.Assign(name: string, body: Expr) = transact (fun () -> vars.[name] <- body)
    /// Removes the variable's binding. Gives false when the name had no binding.
    member _.Unassign(name: string) = transact (fun () -> vars.Remove name)
    member _.Define(name: string, ps: string list, body: Expr) =
        transact (fun () -> funs.[name.ToLowerInvariant()] <- (ps, body))
    /// Removes a custom unit from name lookup. Gives false when the name was not registered.
    member _.RemoveCustomUnit(name: string) = transact (fun () -> units.Remove name)
    /// Removes every custom unit and gives the number removed.
    member _.ClearCustomUnits() =
        transact (fun () ->
            let count = units.Count
            units.Clear()
            count)
    member _.AddCustomUnits(names: seq<string>) =
        let fresh = names |> Seq.filter (fun n -> not (units.Contains n)) |> Seq.toList
        if not fresh.IsEmpty then transact (fun () -> for n in fresh do units.Add n |> ignore)

/// State threaded through a parse: the custom units known so far, seeded from the `Env` and
/// extended by `defunit:` and by `2 widgets` as the parse goes, so later text can use
/// `widget` as a unit. Call arguments reserve commas until a grouped expression begins.
/// Inside a list, a line break is whitespace.
type ParseState =
    { CustomUnits: Set<string>
      CommaSeparatesArguments: bool
      LineBreakIsSpace: bool }
