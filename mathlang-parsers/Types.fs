module SimpleSymbolics.MathLang.Types
 
open MathNet.Symbolics 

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
    | Log of Expr * Expr
    | FormatFloat of Expr
    | SolveFor of Expr * Expr          
    | Differential of Expr * Expr 
    | Equation of Expr * Expr        
    | FormatToEnglish of Expr * int option 
    | DefineFunction of string * string list * Expr
    | UserFunctionCall of string * Expr list

/// A built-in function: the range of argument counts it accepts, and its implementation.
type Builtin =
    { MinArgs: int
      MaxArgs: int
      Apply: Expression list -> Expression }

 