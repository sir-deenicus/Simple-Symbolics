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
    /// `name -> body`, a function of one parameter.
    | Lambda of string * Expr
    /// `[a; b, "label"; "comment"]`, kept as written until a consumer reads an entry.
    | List of ListEntry list
    /// `trace start list`. The steps give a list: a List node or a name bound to one.
    | Trace of start: Expr * startText: string * steps: Expr
    /// An item of a trace line's chain, wrapped by the evaluator. The parser never builds it.
    | Recorded of position: int * Expr
    | Hold of Expr
    /// `open x` removes the assignment of x.
    | Open of string

/// A list entry: an expression or section with its written text and optional label, or a comment.
and ListEntry =
    | Item of written: string * Expr * label: string option
    | Text of string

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
    member internal _.TryRunBounded(f: unit -> Expression) = lane.TryRun(limit, f)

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
    //TODO: Env needs operations to clear all custom units, remove a specific custom unit, and list the custom units.
    member _.AddCustomUnits(names: seq<string>) =
        let fresh = names |> Seq.filter (fun n -> not (units.Contains n)) |> Seq.toList
        if not fresh.IsEmpty then transact (fun () -> for n in fresh do units.Add n |> ignore)

/// What the evaluator sees while computing one result. The lookups go through the adaptive
/// token the result is being built with, which is what records its dependencies.
type Scope =
    { Var: string -> Expr option
      Fun: string -> (string list * Expr) option
      IsCustomUnit: string -> bool
      Now: DateTimeOffset
      Zone: TimeZoneInfo
      /// Runs a simplify, expand or factor call, named by its command label, on its input
      /// expressions. The first input is the expression the command transforms, and that input
      /// is the value when the call times out or the session's lane is occupied.
      Bounded: string -> Expression list -> (unit -> Expression) -> Expression }

/// State threaded through a parse: the custom units known so far, seeded from the `Env` and
/// extended by `defunit:` and by `2 widgets` as the parse goes, so later text can use
/// `widget` as a unit. Call arguments reserve commas until a grouped expression begins.
/// Inside a list, a line break is whitespace.
type ParseState =
    { CustomUnits: Set<string>
      CommaSeparatesArguments: bool
      LineBreakIsSpace: bool }
