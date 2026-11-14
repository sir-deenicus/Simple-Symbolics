
#load @"C:\Users\cybernetic\Jupyter-Notebooks\maths-repl.fsx"

open MathNet.Numerics
open Prelude.Common
open System
open MathNet.Symbolics.Core
open MathNet.Symbolics
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Utils 
open MathNet.Symbolics.Differentiation 
open MathNet.Symbolics.LinearAlgebra
open MathNet.Symbolics.Core.Vars
open MathNet.Symbolics.Summation
open MathNet.Symbolics.Units
open MathNet.Symbolics.NumberTheory
open Expression


// In certain cases, it is useful to propagate information of what restrictions are placed on domain and ranges as functions are composed. To get some insights on this, I'll be investigating cos, arccos, sqrt and log.

//For a start, it is useful to have a way to represent domains and ranges and attach them to an expression or a function. A variable has a domain that is just itself. These can then be composed together.

[<RequireQualifiedAccess>]
type ApplyAble =
    | Sqrt
    | Log
    | Exp
    | Cos
    | ArcCos

type VarType =
    | Var of Expression
    | Application of ApplyAble

let getVar =
    function
    | Var x -> x
    | _ -> failwith "Not Var"

let getFunc = function
    | Application f -> f
    | _ -> failwith "error"

let fapply x =
    function
    | ApplyAble.Sqrt -> sqrt x
    | ApplyAble.Exp -> exp x
    | ApplyAble.Log -> ln x
    | ApplyAble.Cos -> cos x
    | ApplyAble.ArcCos -> arccos x

//The task is to get the range (output of one function) to agree with the domain (input of the other) by taking the intersection from their overlap.

let align (range1, range2) (domain1, domain2) =
    match (tryNumber range1, tryNumber range2),
          (tryNumber domain1, tryNumber domain2) with
    | (Some r1, Some r2), (Some d1, Some d2) -> //What is overlap?
        if r1 >= d1 && r2 <= d2 then (range1, range2) //is (r1,r2) inside? eg (3, 4) (2,5)-> (3,4)
        elif r1 <= d1 && r2 >= d1 && r2 <= d2 then (domain1, range2) // r1--d1--r2--d2? (1,3) (2,5)-> (2,3)
        elif r1 >= d1 && r1 <= d2 && r2 >= d2 then (range1, domain2) //d1--r1--d2--r2
        elif r1 <= d1 && r2 >= d2 then (domain1, domain2) //(d1,d2) is contained in (r1,r2)
        else failwith "No intersection"
    | _ -> failwith "No intersection"

let deduceRange =
    function
    | (ApplyAble.Log, (Number n, Number m), _) when n >= 0N && m <= 1N ->
        -infinity, 0Q
    | (f, (Number _ as n, (Number _ as m)), _) -> fapply n f, fapply m f
    | (f, (n,m), _) when Expression.isNumber n && isNumber m -> fapply n f, fapply m f
    | (_, _, r) -> r

let applyRange =
    function
    | (f, (n, m)) ->
        fapply n f |> Expression.FullSimplify,
        fapply m f |> Expression.FullSimplify

type Composer =
    { Domain : Expression * Expression
      Range : Expression * Expression
      Expr : VarType
      Depth : int
      Input : Composer option }

    static member New(x) =
        { Range = -infinity, infinity
          Domain = x, x
          Expr = Var x
          Depth = 0
          Input = None }

    static member New(range, x) =
        { Range = range
          Domain = x, x
          Expr = Var x
          Depth = 0
          Input = None }

    static member New(domain, range, f) =
        { Range = range
          Domain = domain
          Expr = Application f
          Depth = 0
          Input = None }

    member r.ToExpr() =
        match r.Expr with
        | Application f ->
            match r.Input with
            | None -> failwith "construction error"
            | Some v -> fapply (v.ToExpr()) f
        | Var x -> x

    member r.Apply(x : Composer) =
        let f = getFunc r.Expr
        let domain' = align x.Range r.Domain
        { Range = deduceRange (f, domain', r.Range)
          Input = Some x
          Domain = domain'
          Depth = x.Depth + 1
          Expr = Application(f) }

    //After the function has worked out domains from a forward pass, a backwards pass then needs to work out--to then work backwards to adjust the domains and ranges at each level of iteration/application below root to be correct with respect to the one above. This involves solving for x in a simple dummy equation of f(x) = r where f is the applied function. The allowable range of the final input to the function can be worked out in this way.
    member r.Align() =
        // Only literals, infinities and identical expressions give exact endpoint comparisons here.
        let atMost a b =
            match a, b with
            | _ when a = b -> true
            | NegativeInfinity, _ | _, PositiveInfinity -> true
            | Number l, Number u -> l <= u
            | _ -> false

        let contained (lo, hi) (lower, upper) =
            atMost lower lo && atMost hi upper

        let direction f (lo, hi) =
            match f with
            | ApplyAble.Exp -> Some true
            | ApplyAble.Log ->
                match lo with
                | Number n when n.IsPositive -> Some true
                | _ -> None
            | ApplyAble.Sqrt when atMost 0Q lo -> Some true
            | ApplyAble.ArcCos when contained (lo, hi) (-1Q, 1Q) -> Some false
            | ApplyAble.Cos when contained (lo, hi) (0Q, pi) -> Some false
            | _ -> None

        let preimage f domain (lo, hi) =
            let inverse endpoint =
                let equation = Equations.Equation(fapply x f, endpoint)
                match Solving.solveForChecked Solving.ScalarDomain.Real x equation with
                | Result.Ok [{ Conditions = []; Outcome = Solving.SolveOutcome.ExactRoot value }] -> Some value
                | _ -> None
            match direction f domain with
            | Some increasing when atMost lo hi ->
                match inverse lo, inverse hi with
                | Some a, Some b ->
                    let bounds = if increasing then a, b else b, a
                    if contained bounds domain then Some bounds else None
                | _ -> None
            | _ -> None

        let rec downprop requested (node : Composer) =
            match node.Expr, node.Input with
            | Var _, _ when contained requested node.Range -> { node with Range = requested }
            | Application f, Some input when contained requested node.Range ->
                let domain =
                    if requested = node.Range then Some node.Domain
                    else preimage f node.Domain requested
                match domain with
                | Some bounds ->
                    { node with Range = requested; Domain = bounds; Input = Some (downprop bounds input) }
                | None -> node
            | _ -> node

        match r.Depth, r.Expr, r.Input with
        | 1, Application f, Some _ ->
            match direction f r.Domain with
            | Some increasing ->
                let a, b = applyRange (f, r.Domain)
                let bounds = if increasing then a, b else b, a
                if contained bounds r.Range then downprop bounds { r with Range = bounds }
                else downprop r.Range r
            | None -> downprop r.Range r
        | _ -> downprop r.Range r

let rsqrt = Composer.New((0Q, infinity), (0Q, infinity), ApplyAble.Sqrt)
let logx = Composer.New((0Q, infinity), (-infinity, infinity),ApplyAble.Log)
let cosx = Composer.New((-infinity, infinity), (-1Q, 1Q), ApplyAble.Cos)
let arccosx = Composer.New((-1Q, 1Q), (-pi/2, pi/2), ApplyAble.ArcCos)
let expx = Composer.New((-infinity, infinity), (0Q, infinity),ApplyAble.Exp)


let x1 = Composer.New(x)
let x2 = Composer.New((0Q,1Q), x)

expx.Apply(Composer.New((-infinity,0Q), x)).Align()

logx.Apply x2

(cosx.Apply x2).Range |> snd |> Expression.FullerSimplify

logx.Apply(cosx.Apply x2)

logx.Apply(cosx.Apply x2).Align()

arccosx.Apply(Composer.New((Constants.e,Constants.e),Constants.e))

let zz = rsqrt.Apply(logx.Apply(cosx.Apply x1))
zz
zz.Align()
zz.ToExpr() |> replaceSymbol 0Q x |> Expression.toFloat

