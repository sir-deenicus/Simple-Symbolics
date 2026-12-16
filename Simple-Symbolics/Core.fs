/// <summary>
/// Core symbolic expression types, constructors, simplification, replacement, and structural analysis utilities.
/// </summary> 
module MathNet.Symbolics.Core

open MathNet.Symbolics
open MathNet.Numerics
open System
open MathNet.Symbolics.Utils
open Prelude.Common
open MathNet.Symbolics.NumberProperties 

/// Natural logarithm operator alias
let ln = Operators.ln
/// Inverse tangent operator alias
let arctan = Operators.arctan
/// Secant operator alias
let sec = Operators.sec
/// Secant operator alias (long form)
let secant = Operators.sec

/// Create a symbolic expression from a string identifier
let symbol = Operators.symbol
/// Shorthand alias for symbol
let V = symbol
/// Prefix operator for rapid symbol creation from strings, e.g., !"x"
let (!) (str:string) = symbol(str)

/// <summary>
/// Predefined symbol descriptors for common physical and mathematical quantities.
/// </summary>
module Desc =
    let power = symbol "power"
    let energy = symbol "energy"
    let force = symbol "force"
    let energyflux = symbol "energyflux"
    let volume = symbol "volume"
    let velocity = symbol "velocity"
    let accel = symbol "accel"
    let time = symbol "time"
    let mass = symbol "mass"
    let length = symbol "length"
    let temperature = symbol "temperature"
    let current = symbol "current"
    let currency = symbol "currency"
    let charge = symbol "charge"
    let naira =  symbol "naira"
    let bpound = symbol "gbp"
    let dollar = symbol "dollar"
    let density = symbol "density"

    let Names =
        set
            [   
                "power"
                "energy"
                "force"
                "energyflux"
                "volume"
                "velocity"
                "accel"
                "time"
                "mass"
                "length"
                "temperature"
                "current" ]

/// <summary>
/// Predefined single-letter variable symbols for convenient use in expressions.
/// </summary>
module Vars =
    let a = symbol "a"
    let b = symbol "b"
    let c = symbol "c"
    let d = symbol "d"
    let e = symbol "e"
    let f = symbol "f"
    let g = symbol "g"
    let h = symbol "h"
    let i = symbol "i"
    let j = symbol "j"
    let k = symbol "k"
    let l = symbol "l"
    let m = symbol "m"
    let n = symbol "n"
    let o = symbol "o"
    let p = symbol "p"
    let q = symbol "q"
    let r = symbol "r"
    let s = symbol "s"
    let t = symbol "t"
    let u = symbol "u"
    let v = symbol "v"
    let w = symbol "w"
    let x = symbol "x"
    let y = symbol "y"
    let z = symbol "z"
    let t0 = symbol "t_0"
    let t1 = symbol "t_1"
    let t2 = symbol "t_2"
    let x0 = symbol "x_0"
    let x1 = symbol "x_1"
    let x2 = symbol "x_2"
    let x3 = symbol "x_3"
    let v0 = symbol "v_0"
    let y0 = symbol "y_0"
    let y1 = symbol "y_1"
    let y2 = symbol "y_2"

    let A = V"A"
    let B = V"B"
    let C = V "C"
    let D = V"D"
    let E = V"E"
    let F = V"F"
    let G = V"G"
    let H = V"H"
    let I = V"I"
    let J = V "J"
    let K = V "K"
    let L = V "L"
    let M = V "M"
    let N = V "N"
    let O = V "O"
    let P = V "P"
    let Q = V "Q"
    let R = V"R"
    let S = V"S"
    let T = V "T"
    let U = V"U"
    let W = V"W"
    let X = V"X"
    let Y = V"Y"
    let Z = V"Z"

    let Pi = Constants.pi

    let ofChar (c:char) = symbol (string c)

/// <summary>
/// Provides access to Greek-letter variable symbols and selected Latin uppercase symbols.
/// Automatically adapts to the current expression format (infix vs. LaTeX).
/// </summary>
type Vars() =
    //Α α, Β β, Γ γ, Δ δ, Ε ε, Ζ ζ, Η η, Θ θ, Ι ι, Κ κ, Λ λ, Μ μ, Ν ν, Ξ ξ, Ο ο, Π π, Ρ ρ,  σ,Ω ω.
    static member internal letter greek latex =
        match expressionFormat with
        | InfixFormat -> greek
        | _ -> latex
    static member D = V"D"
    static member V = V"V"
    static member alpha = Vars.letter "α" "\\alpha" |> V
    static member beta = Vars.letter "β" "\\beta" |> V
    static member gamma = Vars.letter "γ" "\\gamma" |> V
    static member Gamma = Vars.letter "Γ" "\\Gamma" |> V
    static member delta = Vars.letter "δ" "\\delta" |> V
    static member Delta = Vars.letter "Δ" "\\Delta"  |> V
    static member epsilon = Vars.letter "ϵ" "\\epsilon" |> V
    static member vepsilon = Vars.letter "ε" "\\varepsilon" |> V
    static member zeta = Vars.letter "ζ" "\\zeta" |> V 
    static member eta = Vars.letter "η" "\\eta" |> V
    static member phi = Vars.letter "ϕ" "\\phi" |> V
    //curly phi
    static member vphi = Vars.letter "φ" "\\varphi" |> V
    static member Phi = Vars.letter "Φ" "\\Phi" |> V
    static member iota = Vars.letter "ι" "\\iota" |> V
    static member Lambda = Vars.letter "Λ" "\\Lambda" |> V
    static member lambda = Vars.letter "λ" "\\lambda" |> V
    static member mu = Vars.letter "μ" "\\mu" |> V
    static member nu = Vars.letter "v" "\\nu" |> V
    static member xi = Vars.letter "ξ" "\\xi" |> V
    static member Xi = Vars.letter "Ξ" "\\Xi" |> V
    static member psi = Vars.letter "ψ" "\\psi" |> V
    static member Theta = Vars.letter "Θ" "\\Theta" |> V
    static member theta = Vars.letter "θ" "\\theta" |> V
    static member tau = Vars.letter "τ" "\\tau" |> V
    static member rho = Vars.letter "ρ" "\\rho" |> V
    static member sigma = Vars.letter "σ" "\\sigma" |> V
    static member omega = Vars.letter "ω" "\\omega" |> V
    static member Omega = Vars.letter "Ω" "\\Omega" |> V

//==========================================

/// <summary>
/// Build a map from symbol name strings to symbolic identifier expressions.
/// </summary>
/// <param name="l">A list of names.</param>
/// <returns>A map from name to `Identifier(Symbol name)` expressions.</returns>
let mkSymbolMap l = l |> List.map (fun s -> s, symbol s) |> Map

/// <summary>
/// Get the string name of a symbol identifier.
/// </summary>
/// <param name="x">An expression to inspect.</param>
/// <returns>The symbol name for `Identifier(Symbol s)`, otherwise an empty string.</returns>
let symbolString =
    function
    | Identifier(Symbol s) -> s
    | _ -> ""

/// <summary>
/// Replace occurrences of a symbol in `f` with `r`.
/// </summary>
/// <param name="doall">If true, also replaces symbols in function application headers.</param>
/// <param name="r">Replacement expression.</param>
/// <param name="x">Symbol to find.</param>
/// <param name="f">Input expression to process.</param>
/// <returns>New expression with replacements applied.</returns>
let rec replaceSymbolAux doall r x f =
    let rec loop =
        function
        | Number _ as n when n = x -> r
        | Identifier _ as var when var = x -> r
        | Power(f, n) -> Power(loop f, loop n)
        | Function(fn, f) -> Function(fn, loop f)
        | Product l -> Product(List.map loop l)
        | Sum l -> Sum(List.map loop l)
        | Id (v,str) -> Id(loop v,str)
        | Definition(a,b, s) -> Definition(loop a, loop b, s)
        | Generic(a, ty) -> Generic(loop a, ty)
        | FunctionN(Probability, h::t) -> FunctionN(Probability, h::(List.map loop t))
        | Summation(fx,var,start, stop) -> summation var (loop start) (loop stop) (loop fx)
            
        | IsFunctionExpr(Identifier (Symbol _), x,ex) when doall -> Fn.fx2 (loop x) (loop ex)
        | IsFunctionExpr(Identifier (Symbol _), x,ex) -> Fn.fx2 x (loop ex)
        | FunctionN(fn, l) -> FunctionN(fn, List.map loop l)
        | IsDerivative(f, x, dx) -> FunctionN(f, [loop x; dx ])
        | Tupled l -> Tupled(List.map loop l)
        | x -> x
    loop f

/// <summary>
/// Replace the first instance of symbol `x` with `r` in expression `f`.
/// </summary>
let replaceSymbolWith r x f = replaceSymbolAux false r x f

/// <summary>
/// Replace all instances of symbol `x` with `r` in expression `f`.
/// </summary>
let replaceSymbolAllWith r x f = replaceSymbolAux true r x f

/// <summary>
/// Check if symbol `x` appears in expression `f`.
/// </summary>
/// <param name="x">Symbol to find.</param>
/// <param name="f">Target expression.</param>
/// <returns>True if found, false otherwise.</returns>
let rec containsVar x =
    function
    | Identifier _ as sy when sy = x -> true
    | Power(p, n) -> containsVar x n || containsVar x p
    | Function(_, fx) -> containsVar x fx
    | Generic (y,_) -> containsVar x y
    | Definition(y,z,_) -> containsVar x y || containsVar x z
    | Id (y,_) -> containsVar x y
    | Product l | Sum l | FunctionN(_, l) | Tupled l -> List.exists (containsVar x) l
    | _ -> false

/// <summary>
/// Check whether any identifier occurs in expression `f`.
/// </summary>
/// <param name="f">Target expression.</param>
/// <returns>True if an `Identifier` exists anywhere in `f`.</returns>
let rec containsAnyVar =
    function
    | Identifier _ -> true
    | Power(p, n) -> containsAnyVar n || containsAnyVar p
    | Id (fx, _)
    | Generic(fx, _)
    | Function(_, fx) -> containsAnyVar fx
    | Definition(a,b, _) -> containsAnyVar a || containsAnyVar b
    | Product l | Sum l | FunctionN(_, l) | Tupled l -> List.exists containsAnyVar l
    | _ -> false

/// <summary>
/// Replace identifiers in expression `e` using a sequence of (from,to) mappings.
/// </summary>
/// <param name="vars">Sequence of replacement pairs `(target -> replacement)`.</param>
/// <param name="e">Expression to map.</param>
/// <returns>Expression with symbol replacements applied.</returns>
let replaceSymbols (vars : seq<_>) e =
    let map = dict vars
    let rec loop = function
        | Identifier _ as var when map.ContainsKey var -> map.[var]
        | Power(f, n) -> Power(loop f, loop n)
        | Function(fn, f) -> Function(fn, loop f)
        | Id (x,strtag) -> Id(loop x, strtag)
        | Definition(a,b,s) -> Definition(loop a, loop b,s)
        | Generic(x, ty) -> Generic (loop x, ty)
        | Product l -> Product(List.map loop l)
        | Sum l -> Sum(List.map loop l)
        | FunctionN(fn, l) -> FunctionN(fn, List.map loop l)
        | Tupled l -> Tupled(List.map loop l)
        | x -> x
    loop e


/// <summary>
/// Utilities for analyzing and transforming the structural shape of symbolic expressions.
/// </summary>
/// <remarks>
/// Includes operations for measuring expression width/depth/size, navigating by depth/location,
/// filtering and mapping subexpressions, and partitioning sums/products.
/// </remarks>
module Structure =
    /// <summary>
    /// Compute the horizontal size of an expression tree.
    /// </summary>
    /// <param name="expr">Expression to measure.</param>
    /// <returns>Width (number of root-level tokens across the tree).</returns>
    let rec width =
        function
        | Undefined
        | Constant _
        | Identifier _
        | Approximation _
        | Number _
        | IntervalF _
        | Parameter _
        | ComplexInfinity
        | PositiveInfinity
        | NegativeInfinity -> 1
        | Generic(x,_)
        | Definition(x,_,_)
        | Id (x, _) -> width x
        | Power(x, n) -> width x + 1 + width n
        | FunctionN(fn, x::_) when functionFirstTermOnly fn -> width x + 1
        | Product l | Sum l | FunctionN(_, l) | Tupled l -> List.sumBy width l
        | Interval(a, b) -> width a + width b
        | Function(_, x) -> width x + 1

    /// <summary>
    /// Compute the vertical depth of an expression tree.
    /// </summary>
    /// <param name="expr">Expression to measure.</param>
    /// <returns>Depth (maximum nesting level) for the expression.</returns>
    let rec depth =
        function
        | Undefined
        | Constant _
        | Identifier _
        | Approximation _
        | Number _
        | IntervalF _
        | Parameter _
        | ComplexInfinity
        | PositiveInfinity
        | NegativeInfinity -> 1
        | Generic(x,_)
        | Definition(x,_,_)
        | Id (x, _) -> depth x
        | Power(x, n) -> (max (depth x) (depth n)) + 1
        | FunctionN(fn, x::_) when functionFirstTermOnly fn -> depth x + 1
        | Product l | Sum l | FunctionN(_, l) | Tupled l ->
            1 + List.fold (fun d e -> max d (depth e)) 0 l
        | Interval(a, b) -> 1 + max (depth a) (depth b)
        | Function(_, x) -> depth x + 1

    /// <summary>
    /// Compute a combined complexity metric as width + depth.
    /// </summary>
    /// <param name="e">Expression to measure.</param>
    /// <returns>Combined structural size.</returns>
    let size e = width e + depth e

    ///isolate "extracts" exprToIsolate from expr by dividing expr by exprToIsolate
    ///applying hold to that result and multiplying the result by exprToIsolate
    ///This is useful for keeping vector type variables from mixing with exressions
    let isolate (exprToIsolate) expr = isolate exprToIsolate expr

    ///isolate "extracts" exprToIsolate from expr by dividing expr by exprToIsolate
    ///applying hold to that result and multiplying the result by exprToIsolate
    ///This is useful for keeping vector type variables from mixing with exressions
    ///This version adds a tag to the sealed variable. Tagged variables aren't simplified by default and require fullsimplify to be removed. They can allow more precise editing of expressions.
    let isolateTagged (exprToIsolate) tag expr = isolateTagged tag exprToIsolate expr

    ///holdAndIsolate is a common pattern where we eg multiply by a quantity we want to keep isolated.
    ///it takes a binary function f, (such as multiplication) and applies it as f a (hold b) |> isolate (hold b)
    let holdAndIsolate f a b = holdAndIsolate f a b

    ///holdAndIsolate is a common pattern where we eg multiply by a quantity we want to keep isolated.
    ///it takes a binary function f, (such as multiplication) and applies it as f a (hold b) |> isolate (hold b)
    ///This version adds a tag to the sealed variable. Tagged variables aren't simplified by default and require fullsimplify to be removed. They can allow more precise editing of expressions.
    let holdAndIsolateTagged f tag a b = holdAndIsolateTagged f tag a b

    /// <summary>
    /// Compute the average depth of child nodes in the expression.
    /// </summary>
    /// <param name="expr">Expression to inspect.</param>
    /// <returns>Average nested depth of child elements for composite expressions.</returns>
    let averageDepth =
        function
        | Sum l | Product l | FunctionN(_, l) -> List.averageBy (depth >> float) l
        | e -> float (depth e)

    /// <summary>
    /// Compute the average width of child nodes in the expression.
    /// </summary>
    /// <param name="expr">Expression to inspect.</param>
    /// <returns>Average width for composite expressions.</returns>
    let averageWidth =
        function
        | Sum l | Product l | FunctionN(_, l) -> List.averageBy (width >> float) l
        | e -> float (depth e)

    /// <summary>
    /// Compute number of top-level terms for Sum and Product aggregate nodes.
    /// </summary>
    /// <param name="expr">Expression to inspect.</param>
    /// <returns>Number of elements in sum/product, else 1.</returns>
    let rootWidth =
        function
        | Sum l | Product l -> List.length l
        | _ -> 1

    /// <summary>
    /// Splits an expression into two parts based on a predicate.
    /// </summary>
    /// <remarks>
    /// For <c>Sum</c> or <c>Product</c>, terms/factors satisfying the predicate are grouped into the first result,
    /// while the remainder forms the second result. For atomic expressions, returns <c>(Some f, undefined)</c> if matched,
    /// or <c>(None, f)</c> otherwise.
    /// </remarks>
    /// <param name="func">Predicate applied to each subexpression.</param>
    /// <returns>Tuple of (matched expression option, remaining expression).</returns>
    let partition func =
        function
        | Sum l ->
            let a,b = List.partition func l
            match a with
            | [] -> None, List.sum b
            | _ -> Some (List.sum a), List.sum b
        | Product l ->
            let a,b = List.partition func l
            match a with
            | [] -> None, List.reduce (*) b
            | _ -> Some(List.reduce (*) a), List.reduce (*) b
        | f -> if func f then Some f, Operators.undefined else None, f

    /// <summary>
    /// Filters terms or factors from an expression based on a predicate.
    /// </summary>
    /// <remarks>
    /// For <c>Sum</c>, keeps only matching terms and re-sums them. For <c>Product</c>, keeps only matching factors and re-multiplies them.
    /// Unlike <c>partition</c>, this returns only the matching portion; non-matching terms are discarded.
    /// For atomic expressions, returns the expression if it matches the predicate, or <c>undefined</c> otherwise.
    /// </remarks>
    /// <param name="func">Predicate to select which terms/factors to keep.</param>
    /// <returns>Filtered expression containing only matching components, or <c>undefined</c> if none match.</returns>
    let filterSumOrProduct func =
        function
        | Sum l ->
            List.filter func l
            |> List.sum
        | Product l ->
            List.filter func l
            |> List.fold (*) 1Q
        | f -> if func f then f else Operators.undefined

    /// <summary>
    /// Checks whether any immediate child of an expression (if compound) or the expression itself (if not compound) satisfies the predicate.
    /// </summary>
    /// <remarks>
    /// For <c>Sum</c>, <c>Product</c>, or <c>FunctionN</c>, tests each child element.
    /// For atomic expressions, tests the expression itself. Does not recurse into nested structures.
    /// </remarks>
    /// <param name="func">Predicate function to test each child.</param>
    /// <returns>True if any immediate child satisfies the predicate.</returns>
    let existsInNode func =
        function
        | Sum l | Product l | FunctionN(_, l) -> List.exists func l
        | f -> func f

    /// <summary>
    /// Recursively traverses the entire expression tree, checking if any node satisfies the predicate.
    /// </summary>
    /// <remarks>
    /// Performs a depth-first search across all nodes including nested structures like <c>Power</c>,
    /// <c>Function</c>, <c>Definition</c>, <c>Id</c>, <c>Generic</c>, and compound expressions.
    /// </remarks>
    /// <param name="func">Predicate to evaluate for each node in the tree.</param>
    /// <returns>True when at least one node anywhere in the tree satisfies <c>func</c>.</returns>
    let rec exists func =
        function
        | Undefined as un -> func un
        | Identifier _ as i -> func i
        | Number _ as n -> func n
        | Approximation _ as r -> func r
        | Id (x, _) as idx -> func idx || exists func x
        | Generic(x, _) as t -> func t || exists func x
        | Definition(a, b,_) as def ->
            func def || exists func a || exists func b
        | Power(p, n) as pow ->
            func pow || exists func n || exists func p
        | Function(_, fx) as f -> func f || exists func fx
        | (Product l | Sum l | FunctionN(_, l)) as expr ->
            func expr || List.exists (exists func) l
        | _ -> false

    /// <summary>
    /// Finds the first node in pre-order traversal that satisfies the predicate.
    /// </summary>
    /// <remarks>
    /// Traverses the expression tree depth-first, checking each node before its children.
    /// Returns immediately upon finding the first match, making it efficient for early-exit searches.
    /// </remarks>
    /// <param name="func">Predicate to match nodes.</param>
    /// <returns><c>Some expr</c> for the first matching node, or <c>None</c> if no match is found.</returns>
    let rec first func =
        function
        | Identifier _ as i ->
            if func i then Some i
            else None
        | Definition(a,b, _)
        | Power(a, b) as expr ->
            if func expr then Some expr
            else List.tryPick (first func) [ a; b ]
        | Id (fx, _) as f -> 
            if func f then Some f
            else first func fx
        | Generic(fx, _) 
        | Function(_, fx) as f ->
            if func f then Some f
            else first func fx
        | FunctionN(fn, x::_ ) as f when functionFirstTermOnly fn ->
            if func f then Some f
            else first func x
        | (Product l | Sum l | FunctionN(_, l)) as expr ->
            if func expr then Some expr
            else List.tryPick (first func) l
        | _ -> None

    /// <summary>
    /// Collects all distinct subexpressions for which the predicate returns <c>Some</c>.
    /// </summary>
    /// <remarks>
    /// Traverses the entire expression tree and gathers unique nodes where the predicate function
    /// returns <c>Some value</c>. Useful for extracting specific patterns or components from expressions.
    /// </remarks>
    /// <param name="f">Predicate function returning <c>Some x</c> for nodes to collect, or <c>None</c> to skip.</param>
    /// <param name="expr">Expression to traverse.</param>
    /// <returns>Set of distinct matching subexpressions.</returns>
    let collectDistinctWith f expr =
        Structure.collectAllDistinct (fun x ->
            if f x then Some x
            else None) expr

    /// <summary>
    /// Recursively filters the expression tree, keeping only nodes where the predicate holds.
    /// </summary>
    /// <remarks>
    /// Traverses the tree and rebuilds it, retaining only matching nodes. For compound expressions
    /// (<c>Sum</c>, <c>Product</c>), matching children are recombined. Non-matching containers
    /// may still be retained if their children match. Returns <c>None</c> when no nodes match.
    /// </remarks>
    /// <param name="filter">Predicate determining which nodes to retain.</param>
    /// <returns>Filtered expression tree containing only matching nodes, or <c>None</c> if empty.</returns>
    let rec recursiveFilter filter =
        function
        | Number _ as n when not (filter n) -> None
        | Number _ as n -> Some n
        | Identifier _ as var when not (filter var) -> None
        | Identifier _ as var -> Some var
        | Id (x,strtag) as e ->
            if filter e then Some e
            else Option.map (fun f -> Id(f,strtag)) (recursiveFilter filter x) 
        | Generic(x,ty) as e ->
            if filter e then Some e
            else Option.map (fun f -> Generic(f,ty)) (recursiveFilter filter x)
        | Definition(a,b,_) as e ->
            match
                (maybe {
                    let! a' = recursiveFilter filter a
                    let! b' = recursiveFilter filter b
                    return Definition(a', b',"")}) with
            | None -> if filter e then Some e else None
            | f -> f
        | Power(f, n) as p ->
            match
                (maybe {
                    let! g = recursiveFilter filter f
                    let! m = recursiveFilter filter n
                    return Power(g, m)}) with
            | None -> if filter p then Some p else None
            | f -> f
        | Product l as prod ->
            let pr = List.map (recursiveFilter filter) l
                     |> List.filterMap Option.isSome Option.get
            match pr with
            | [] -> if filter prod then Some prod else None
            | l -> Some (List.fold (*) 1Q l)
        | Sum l as sum ->
            let suml = List.map (recursiveFilter filter) l
                     |> List.filterMap Option.isSome Option.get
            match suml with
            | [] -> if filter sum then Some sum else None
            | l -> Some (List.sum l)
        | Function _
        | FunctionN _ as fn ->
            if filter fn then Some fn else None
        | _ -> None

    /// <summary>
    /// Splits an expression into two parts: nodes matching the predicate and nodes that don't.
    /// </summary>
    /// <remarks>
    /// Applies <c>recursiveFilter</c> twice—once with the predicate and once with its negation—
    /// to produce a complete partition of the expression tree into matching and non-matching subtrees.
    /// </remarks>
    /// <param name="filter">Predicate to test node inclusion.</param>
    /// <param name="f">Expression to partition.</param>
    /// <returns>Tuple of (matching expression option, non-matching expression option).</returns>
    let recursivePartition filter f =
        let trues = recursiveFilter filter f
        let falses = recursiveFilter (filter >> not) f
        trues, falses

    /// <summary>
    /// Recursively applies a transformation function to all subexpressions within function nodes.
    /// </summary>
    /// <remarks>
    /// Traverses into <c>Function</c>, <c>Power</c>, and <c>FunctionN</c> structures, applying the
    /// mapper to nested expressions. For <c>Probability</c> functions, transforms the second argument.
    /// For other <c>FunctionN</c> types, applies to all arguments (or just the first if <c>functionFirstTermOnly</c>).
    /// </remarks>
    /// <param name="fx">Transformation function to apply recursively within function contexts.</param>
    let rec applyInFunctionRec fx =
        function
        | Function(fn, f) -> Function(fn, applyInFunctionRec fx f)
        | Power(x,n) -> Power(applyInFunctionRec fx x, n)
        | FunctionN(Probability, s::x::rest) ->
            FunctionN(Probability, s::(applyInFunctionRec fx x)::rest)
        | FunctionN(fn, x::parameters) when functionFirstTermOnly fn ->
            FunctionN(fn, (applyInFunctionRec fx x)::parameters)
        | FunctionN(fn, parameters) ->
            FunctionN(fn, List.map (applyInFunctionRec fx) parameters)
        | x -> fx x

    /// <summary>
    /// Applies a transformation function to the immediate children of function nodes (non-recursive).
    /// </summary>
    /// <remarks>
    /// Unlike <c>applyInFunctionRec</c>, this only transforms one level deep within function structures.
    /// Handles <c>Function</c>, <c>Power</c>, and <c>FunctionN</c> nodes, applying the mapper to their
    /// direct child expressions without descending further into nested structures.
    /// </remarks>
    /// <param name="fx">Transformation function to apply to immediate child expressions.</param>
    let applyInFunction fx =
        function
        | Function(fn, f) -> Function(fn,fx f)
        | Power(x,n) -> Power(fx x, n)
        | FunctionN(Probability, s::x::rest) ->
            FunctionN(Probability, s::fx x::rest)
        | FunctionN(fn, x::param) when functionFirstTermOnly fn ->
            FunctionN(fn, fx x::param)
        | FunctionN(fn, xs) ->
            FunctionN(fn, List.map fx xs)
        | x -> x

    /// <summary>
    /// Applies separate transformation functions to the base and exponent of a <c>Power</c> expression.
    /// </summary>
    /// <param name="fx">Mapper for the base expression.</param>
    /// <param name="fe">Mapper for the exponent expression.</param>
    /// <returns>Transformed <c>Power</c> node, or the original expression if not a <c>Power</c>.</returns>
    let mapPower fx fe = function
        | Power(x,n) -> Power(fx x, fe n)
        | x -> x

    /// <summary>
    /// Applies a transformation function only to the exponent of a <c>Power</c> expression.
    /// </summary>
    /// <param name="f">Mapper for the exponent.</param>
    /// <returns>Transformed <c>Power</c> node, or the original expression if not a <c>Power</c>.</returns>
    let mapPowerExponent f = function 
        | Power(x,n) -> Power(x, f n)
        | x -> x
    
    /// <summary>
    /// Applies a transformation function only to the base of a <c>Power</c> expression.
    /// </summary>
    /// <param name="f">Mapper for the base.</param>
    /// <returns>Transformed <c>Power</c> node, or the original expression if not a <c>Power</c>.</returns>
    let mapPowerBase f = function 
        | Power(x,n) -> Power(f x, n)
        | x -> x 

    /// <summary>
    /// Conditionally applies a transformation function if a predicate holds.
    /// </summary>
    /// <param name="fx">Transformation function.</param>
    /// <param name="filter">Predicate to test before applying transformation.</param>
    /// <param name="x">Input expression.</param>
    /// <returns>Transformed expression if predicate holds, otherwise the original.</returns>
    let internal filterApply fx filter x = if filter x then fx x else x

    /// <summary>
    /// Recursively traverses the expression tree, applying a transformation function to nodes that satisfy a predicate.
    /// </summary>
    /// <remarks>
    /// Visits expression children of <c>Id</c>, <c>Generic</c>, <c>Definition</c>, <c>Power</c>,
    /// <c>Function</c>, <c>Product</c>, <c>Sum</c>, <c>Tupled</c>, <c>Interval</c>, and <c>FunctionN</c>.
    /// A <c>FunctionN</c> with <c>Probability</c> and at least two arguments visits only the second argument.
    /// The predicate is evaluated on the node after its visited children have been transformed.
    /// </remarks>
    /// <param name="filter">Predicate determining which nodes to transform.</param>
    /// <param name="fx">Transformation function to apply to matching nodes.</param>
    let rec recursiveMapFilter filter fx =
        function
        | Identifier _ as var when filter var -> fx var
        | Id (x,strtag) ->
            Id(recursiveMapFilter filter fx x, strtag)
            |> filterApply fx filter
        | Generic(x,ty) ->
            Generic(recursiveMapFilter filter fx x, ty)
            |> filterApply fx filter
        | Definition(a, b, _) ->
            Definition (recursiveMapFilter filter fx a, recursiveMapFilter filter fx b, "")
            |> filterApply fx filter
        | Power(f, n) ->
            Power (recursiveMapFilter filter fx f, recursiveMapFilter filter fx n)
            |> filterApply fx filter
        | Function(fn, f) ->
            Function(fn, recursiveMapFilter filter fx f)
            |> filterApply fx filter
        | Product l ->
            Product(List.map (recursiveMapFilter filter fx) l)
            |> filterApply fx filter
        | Sum l ->
            Sum(List.map (recursiveMapFilter filter fx) l)
            |> filterApply fx filter
        | Tupled l ->
            Tupled(List.map (recursiveMapFilter filter fx) l)
            |> filterApply fx filter
        | Interval(a, b) ->
            Interval(recursiveMapFilter filter fx a, recursiveMapFilter filter fx b)
            |> filterApply fx filter
        | FunctionN(Probability, s :: x :: rest) ->
            FunctionN(Probability, s :: recursiveMapFilter filter fx x :: rest)
            |> filterApply fx filter
        | FunctionN(fn, l) ->
            FunctionN(fn, List.map (recursiveMapFilter filter fx) l)
            |> filterApply fx filter
        | x -> filterApply fx filter x

    /// <summary>
    /// Recursively applies a transformation function to every node in the expression tree.
    /// </summary>
    /// <remarks>
    /// Convenience wrapper around <c>recursiveMapFilter</c> that always applies the transformation
    /// (predicate always returns <c>true</c>). Useful for global transformations like simplification passes.
    /// </remarks>
    /// <param name="fx">Transformation function to apply to all nodes.</param>
    /// <param name="e">Expression to transform.</param>
    /// <returns>New expression with transformation applied throughout the tree.</returns>
    let recursiveMap fx e = recursiveMapFilter (fun _ -> true) fx e

    /// <summary>
    /// Converts an expression into a list of its top-level components.
    /// </summary>
    /// <remarks>
    /// For <c>Sum</c>, <c>Product</c>, and <c>Max</c>/<c>Min</c> functions, returns the list of terms/factors/arguments.
    /// For all other expressions, returns a single-item list containing the expression itself.
    /// </remarks>
    let toList =
        function
        | FunctionN(Max,l)
        | FunctionN(Min,l)
        | Sum l | Product l -> l
        | x -> [ x ]

    /// <summary>
    /// Returns the factors of a <c>Product</c> expression as a list.
    /// </summary>
    /// <returns>List of factors if <c>Product</c>, otherwise a list containing only the input expression.</returns>
    let listOfProduct = function
        | Product l -> l
        | f -> [f]

    /// <summary>
    /// Returns the terms of a <c>Sum</c> expression as a list.
    /// </summary>
    /// <returns>List of terms if <c>Sum</c>, otherwise a list containing only the input expression.</returns>
    let listOfSum = function
        | Sum l -> l
        | f -> [f]

    /// <summary>
    /// Maps a transformation function over the top-level terms of a <c>Sum</c> or factors of a <c>Product</c>.
    /// </summary>
    /// <param name="f">Transformation function to apply to each root-level component.</param>
    /// <returns>A new <c>Sum</c> or <c>Product</c> with transformed components, or the original expression if neither.</returns>
    let mapRootList f =
        function
        | Sum l -> Sum(List.map f l)
        | Product l -> Product(List.map f l)
        | x -> x

    /// <summary>
    /// Partitions the factors of a <c>Product</c> by whether they contain a specific variable,
    /// and applies a transformation to the variable-containing part.
    /// </summary>
    /// <remarks>
    /// Separates constant factors (not containing the variable <c>x</c>) from variable-dependent factors.
    /// The constant part is rejoined as a <c>Product</c>, and the variable part is passed to the mapper <c>f</c>.
    /// </remarks>
    /// <param name="x">The variable (symbol) to use for partitioning.</param>
    /// <param name="f">Transformation for the factors containing <c>x</c>.</param>
    /// <returns>Product of constants and the result of <c>f</c> applied to the variable part.</returns>
    let extractNonVariablesAndApplyF x f = function
        | Product l ->
            let hasvar, consts = List.partition (containsVar x) l
            let consts' =
                match consts with
                | [] -> 1Q
                | [ x ] -> x
                | _ -> Product consts

            let vars =
                match hasvar with
                | [] -> 1Q
                | [ x ] -> x
                | _ -> Product hasvar
            consts' * f vars
        | v -> if containsVar x v then f v else v * f 1Q

    /// <summary>
    /// Extracts a leading numerical constant from a <c>Product</c> and applies a transformation to the remainder.
    /// </summary>
    /// <remarks>
    /// If the first factor of a <c>Product</c> is a number, it isolates it and applies <c>f</c> to the rest.
    /// If the expression is not a <c>Product</c> starting with a number, <c>f</c> is applied to the whole expression.
    /// </remarks>
    /// <param name="f">Transformation for the non-constant part of the expression.</param>
    /// <returns>The constant multiplied by the result of <c>f</c>, or just the result of <c>f</c>.</returns>
    let extractConstantAndApplyF (f:Expression->Expression) = function
        | Product (IsNumber c::l) ->
            match l with
            | [] -> c
            | [x] -> c * f x
            | _ -> c * f (Product l)
        | v -> f v
            
    /// <summary>
    /// The superposition principle states that the net response at a given point in space caused by two or more stimuli is the sum of the responses that would have been caused by each stimulus individually.
    /// It can be seen as being about taking linear combinations of functions.
    /// So, if we have a function f(a + b + c) we can do f(a) + f(b) + f(c). This function checks if the given expression is a known linear function and extracts the function and applies it to each term of the sum.
    /// </summary>
    let applySuperpositionPrinciple = function 
        | IsLinearFn ((Sum l), f) -> 
            List.map (fun fx -> f fx) l |> Sum
        | f -> f

    /// <summary>
    /// Merges sums of like linear functions back into one function over a sum:
    /// f(a) + f(b) = f(a + b), when the function context is the same.
    /// </summary>
    let mergeSuperpositionPrinciple =
        let sumOrSingle = function
            | [ term ] -> term
            | terms -> Sum terms

        function
        | Sum terms ->
            let linear, other =
                terms
                |> List.fold
                    (fun (linear, other) term ->
                        match term with
                        | IsLinearFnWithContext(context, inner, rebuild) -> (context, inner, rebuild)::linear, other
                        | _ -> linear, term::other)
                    ([], [])

            let merged =
                linear
                |> List.groupBy (fun (key, _, _) -> key)
                |> List.map (fun (_, group) ->
                    let _, _, rebuild = List.head group
                    group
                    |> List.rev
                    |> List.map (fun (_, inner, _) -> inner)
                    |> sumOrSingle
                    |> rebuild)

            List.rev other @ merged |> sumOrSingle
        | f -> f
    

    /// <summary>
    /// Retrieves a subexpression at a specific horizontal and vertical coordinate if it matches a filter.
    /// </summary>
    /// <remarks>
    /// Traverses the expression tree using a 2D coordinate system where <c>h</c> is the horizontal index (term/factor index)
    /// and <c>v</c> is the vertical depth. Returns <c>Some x</c> if a node at <c>(h, v)</c> satisfies the filter, otherwise <c>None</c>.
    /// </remarks>
    /// <param name="filter">Predicate to test the target node.</param>
    /// <param name="h">Horizontal coordinate (index within a sum/product).</param>
    /// <param name="v">Vertical coordinate (nesting depth).</param>
    /// <param name="expr">Expression to search.</param>
    /// <returns>The matching subexpression, or <c>None</c>.</returns>
    let getAtLocFilter filter h v expr = 
        let rec walk ch cv = function 
        | x when ch = h && cv = v && filter x -> Some x 
        | Function(_, x) -> walk 0 (cv + 1) x   
        | Product l -> horizontal 0 (cv+1) l
        | Power(x, y) -> walk 0 (cv + 1) x |> Option.orElse (walk (ch + 1) (cv + 1) y)
        | Sum l -> horizontal 0 (cv+1) l
        | FunctionN(_,l) -> horizontal 0 (cv + 1) l
        | Id (x,_) -> walk 0 (cv + 1) x
        | _ -> None
        and horizontal ch cv = function
            | [] -> None
            | x :: xs -> 
                //printfn "%A" (Infix.format x, ch,cv)
                match walk ch cv x with 
                | Some x -> Some x
                | None -> horizontal (ch + 1) cv xs
        walk 0 0 expr

    /// <summary>
    /// Retrieves the subexpression at a specific horizontal and vertical coordinate.
    /// </summary>
    /// <param name="h">Horizontal coordinate (index within a sum/product).</param>
    /// <param name="v">Vertical coordinate (nesting depth).</param>
    /// <param name="expr">Expression to search.</param>
    /// <returns>The subexpression at <c>(h, v)</c>, or <c>None</c> if out of bounds.</returns>
    let getAtLoc h v expr = getAtLocFilter (konst true) h v expr

    /// <summary>
    /// Returns a list of all subexpressions paired with their 2D coordinates.
    /// </summary>
    /// <remarks>
    /// Traverses the entire expression tree and collects every node along with its <c>(horizontal, vertical)</c> position.
    /// Useful for visualizing or debugging the structural layout of an expression.
    /// </remarks>
    /// <param name="expr">Expression to traverse.</param>
    /// <returns>List of tuples containing each subexpression and its <c>(h, v)</c> coordinate.</returns>
    let getElementsAndLocations expr =
        let rec walk cv ch = function
        | Function(_, x) as fn -> 
            (fn, (ch, cv))::walk (cv + 1) ch x
        | Power(x, y) as pow -> 
            (pow, (ch, cv))::walk (cv + 1) ch x @ walk (cv + 1) (ch + 1) y
        | Product l as prod -> 
            (prod, (ch, cv))::List.concat (List.mapi (walk (cv + 1)) l)
        | Sum l as sum-> 
            (sum, (ch, cv))::List.concat (List.mapi (walk (cv + 1)) l)
        | FunctionN(_, l) as fn -> 
            (fn, (ch, cv))::List.concat (List.mapi (walk (cv + 1)) l)
        | Id (x,_) as idx -> 
            (idx, (ch, cv))::walk (cv + 1) ch x
        | x -> [ (x, (ch, cv)) ]
        walk 0 0 expr
          
    /// <summary>
    /// Retrieves the first subexpression at a specific depth that matches a filter.
    /// </summary>
    /// <remarks>
    /// Performs a depth-first search and returns the first node encountered at depth <c>v</c>
    /// that satisfies the provided predicate.
    /// </remarks>
    /// <param name="filter">Predicate to test nodes at the target depth.</param>
    /// <param name="v">Target vertical depth.</param>
    /// <param name="expr">Expression to search.</param>
    /// <returns>The first matching subexpression at depth <c>v</c>, or <c>None</c>.</returns>
    let getAtDepthFilter filter v expr =
        let rec walk cv =  
            function 
            | x when cv = v && filter x -> Some x
            | Function(f, x) -> walk (cv + 1) x
            | Power(x, y) -> walk (cv + 1) x |> Option.orElse (walk (cv + 1) y)
            | Product l -> List.tryPick (walk (cv + 1)) l
            | Sum l -> List.tryPick (walk (cv + 1)) l
            | FunctionN(f, l) -> List.tryPick (walk (cv + 1)) l
            | Id (x, _) -> walk (cv + 1) x
            | _ -> None
        walk 0 expr

    /// <summary>
    /// Retrieves the first subexpression at a specific depth.
    /// </summary>
    /// <param name="v">Target vertical depth.</param>
    /// <param name="expr">Expression to search.</param>
    /// <returns>The first subexpression found at depth <c>v</c>, or <c>None</c>.</returns>
    let getAtDepth v expr = getAtDepthFilter (konst true) v expr

    /// <summary>
    /// Applies a transformation function to all nodes at a specific depth, tracking substitutions.
    /// </summary>
    /// <remarks>
    /// Tags are ignored during maps so if you want to change the tag make sure you map on <c>Id _</c>.
    /// Returns the transformed expression along with a list of substitutions made.
    /// </remarks>
    /// <param name="v">Target depth to apply the transformation.</param>
    /// <param name="f">Transformation function.</param>
    /// <param name="expr">Expression to transform.</param>
    /// <param name="substs">Accumulated substitutions list.</param>
    /// <returns>Tuple of (transformed expression, updated substitutions list).</returns>
    let mapAtDepth v f (expr, substs) =
        let rec walk cv = function
            | x when cv = v ->
                let fx = f x
                (fx,  List.removeDuplicates(substs @ [(x, fx)]))
            | Function(f, x) ->
                let (x', r) = walk (cv + 1) x
                (Function (f, x'), r)
            | Power(x, y) ->
                let (x', rx) = walk (cv + 1) x
                let (y', ry) = walk (cv + 1) y
                (Power (x', y'), rx @ ry)
            | Product l ->
                let (l', r) = List.unzip (List.map (walk (cv + 1)) l)
                (Product l', List.concat r)
            | Sum l ->
                let (l', r) = List.unzip (List.map (walk (cv + 1)) l)
                (Sum l', List.concat r)
            | FunctionN(f, l) ->
                let (l', r) = List.unzip (List.map (walk (cv + 1)) l)
                (FunctionN(f, l'), List.concat r)
            | Id (x, strtag) ->
                let (x', r) = walk (cv + 1) x
                (Id (x',strtag), r)
            | x -> (x, substs)
        walk 0 expr
    
    /// <summary>
    /// Applies a transformation function to the node at a specific horizontal and vertical coordinate, tracking substitutions.
    /// </summary>
    /// <remarks>
    /// Tags are ignored during maps so if you want to change the tag make sure you map on <c>Id _</c>.
    /// Returns the transformed expression along with a list of substitutions made.
    /// </remarks>
    /// <param name="h">Horizontal coordinate (index within a sum/product).</param>
    /// <param name="v">Vertical coordinate (nesting depth).</param>
    /// <param name="f">Transformation function.</param>
    /// <param name="expr">Expression to transform.</param>
    /// <param name="substs">Accumulated substitutions list.</param>
    /// <returns>Tuple of (transformed expression, updated substitutions list).</returns>
    let mapAtLoc h v f (expr, substs) =
        let rec walk cv ch = function
            | x when ch = h && cv = v ->
                let fx = f x
                (fx, [(x, fx)])
            | Function(f, x) ->
                let (x', r) = walk (cv + 1) ch x
                (Function (f, x'), r)
            | Power(x, y) ->
                let (x', rx) = walk (cv + 1) ch x
                let (y', ry) = walk (cv + 1) (ch + 1) y
                (Power (x', y'), rx @ ry)
            | Product l ->
                let (l', r) = List.unzip (List.mapi (walk (cv + 1)) l)
                (Product l', List.concat r)
            | Sum l ->
                let (l', r) = List.unzip (List.mapi (walk (cv + 1)) l)
                (Sum l', List.concat r)
            | FunctionN(f, l) ->
                let (l', r) = List.unzip (List.mapi (walk (cv + 1)) l)
                (FunctionN(f, l'), List.concat r)
            | Id (x,strtag) ->
                let (x', r) = walk (cv + 1) ch x
                (Id (x',strtag), r)
            | x -> (x, substs)
        let res, substs' = walk 0 0 expr
        (res, List.removeDuplicates(substs @ substs'))
         
/// <summary>
/// Shorthand for retrieving the subexpression at a specific horizontal and vertical coordinate.
/// </summary>
/// <remarks>
/// Convenience alias for <c>Structure.getAtLoc</c>. Returns the subexpression at position <c>(h, v)</c> in the expression tree,
/// where <c>h</c> is the horizontal index (term/factor position) and <c>v</c> is the vertical depth.
/// </remarks>
/// <param name="h">Horizontal coordinate.</param>
/// <param name="v">Vertical coordinate.</param>
/// <param name="expr">Expression to search.</param>
/// <returns>The subexpression at <c>(h, v)</c>, or <c>None</c>.</returns>
let sget h v expr = Structure.getAtLoc h v expr 

/// <summary>
/// Shorthand for retrieving the subexpression at a specific horizontal and vertical coordinate if it matches a filter.
/// </summary>
/// <remarks>
/// Convenience alias for <c>Structure.getAtLocFilter</c>. Returns the subexpression at position <c>(h, v)</c> only if it satisfies the provided predicate.
/// </remarks>
/// <param name="f">Predicate to test the target node.</param>
/// <param name="h">Horizontal coordinate.</param>
/// <param name="v">Vertical coordinate.</param>
/// <param name="expr">Expression to search.</param>
/// <returns>The matching subexpression, or <c>None</c>.</returns>
let sgetf f h v expr = Structure.getAtLocFilter f h v expr

/// <summary>
/// Shorthand for retrieving the first subexpression at a specific depth.
/// </summary>
/// <remarks>
/// Convenience alias for <c>Structure.getAtDepth</c>. Performs a depth-first search and returns the first node encountered at depth <c>v</c>.
/// </remarks>
/// <param name="v">Target vertical depth.</param>
/// <param name="expr">Expression to search.</param>
/// <returns>The first subexpression found at depth <c>v</c>, or <c>None</c>.</returns>
let sgetd v expr = Structure.getAtDepth v expr

/// <summary>
/// Shorthand for retrieving the first subexpression at a specific depth that matches a filter.
/// </summary>
/// <remarks>
/// Convenience alias for <c>Structure.getAtDepthFilter</c>. Performs a depth-first search and returns the first node at depth <c>v</c> satisfying the predicate.
/// </remarks>
/// <param name="filter">Predicate to test nodes at the target depth.</param>
/// <param name="v">Target vertical depth.</param>
/// <param name="expr">Expression to search.</param>
/// <returns>The first matching subexpression at depth <c>v</c>, or <c>None</c>.</returns>
let sgetdf filter v expr = Structure.getAtDepthFilter filter v expr

/// <summary>
/// Shorthand for recursively applying a transformation function to every node in the expression tree.
/// </summary>
/// <remarks>
/// Convenience alias for <c>Structure.recursiveMap</c>. Traverses the entire expression tree and applies the transformation to all nodes.
/// </remarks>
let recmap = Structure.recursiveMap

/// <summary>
/// Ultra-short alias for <c>recmap</c> (recursive map).
/// </summary>
/// <remarks>
/// Applies a transformation function to every node in the expression tree. Useful for quick inline transformations.
/// </remarks>
let rm = recmap

/// <summary>
/// Shorthand for recursively traversing the expression tree, applying a transformation to nodes that satisfy a predicate.
/// </summary>
/// <remarks>
/// Convenience alias for <c>Structure.recursiveMapFilter</c>. Only transforms nodes where the predicate returns <c>true</c>.
/// </remarks>
let recmapf = Structure.recursiveMapFilter

/// <summary>
/// Ultra-short alias for <c>recmapf</c> (recursive map filter).
/// </summary>
/// <remarks>
/// Conditionally transforms nodes in the expression tree based on a predicate. Useful for targeted transformations.
/// </remarks>
let rmf = recmapf


/// <summary>
/// Core simplification, replacement, structural analysis, and numeric evaluation functions for symbolic expressions.
/// </summary>
module Expression =
    /// <summary>
    /// Rewrite 1 as x*x^-1 (identity based on x * x^-1 = 1).
    /// </summary>
    /// <param name="x">The expression to use as the base.</param>
    /// <returns>A product of <see cref="hold"/> x and <c>x^-1</c>.</returns>
    let ``rewrite 1 as x*x^-1 (=1)`` x = Product [ hold x; x ** -1]

    /// <summary>
    /// Rewrite x^2 as x*x (expand a squared power into a product).
    /// </summary>
    let expandSquare = function
        | Power(x, Number n) when n = 2N -> Product [hold x;x]
        | x -> x
      
    /// <summary>
    /// Determines whether the expression is a <see cref="Product"/> node.
    /// </summary>
    let isProduct =
        function
        | Product _ -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a <see cref="Sum"/> node.
    /// </summary>
    let isSum =
        function
        | Sum _ -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a <see cref="Min"/> or <see cref="Max"/> function node.
    /// </summary>
    let isMinOrMax =
        function
        | FunctionN (Min,_)
        | FunctionN (Max,_) -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a variable (<see cref="Identifier"/> node).
    /// </summary>
    let isVariable =
        function
        | Identifier _ -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is structurally compact (identifier, function, or probability node).
    /// </summary>
    let isCompact =
        function
        | Identifier _ | Function _ | FunctionN(Probability, _) -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a sealed (<see cref="Id"/>) node.
    /// </summary>
    let isSealed = function
        | Id _ -> true 
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a power with a negative numeric exponent.
    /// </summary>
    let isNegativePower =
        function
        | Power(_, Number n) -> n < 0N
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a <see cref="Power"/> node.
    /// </summary>
    let isPower =
        function
        | Power(_, _) -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a <see cref="Power"/> node whose base satisfies the given predicate.
    /// </summary>
    /// <param name="f">Predicate to test the base expression.</param>
    let isPowerWithBase f =
        function
        | Power(x, _) when f x -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a <see cref="Power"/> node whose exponent satisfies the given predicate.
    /// </summary>
    /// <param name="f">Predicate to test the exponent expression.</param>
    let isPowerWithExponent f =
        function
        | Power(_, y) when f y -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression is a <see cref="NaN"/> (not-a-number) floating-point approximation.
    /// </summary>
    let isNaN = function 
        | Approximation (Real r) -> Double.IsNaN r
        | _ -> false

    /// <summary>
    /// Determines whether the expression contains a logarithm (<see cref="Ln"/> or <see cref="Log"/>).
    /// </summary>
    let containsLog =
        function
        | Function(Ln, _)
        | FunctionN(Log, _) -> true
        | _ -> false

    /// <summary>
    /// Determines whether the expression contains a trigonometric function (<see cref="Sin"/>, <see cref="Cos"/>, <see cref="Tan"/>, or their inverses).
    /// </summary>
    let containsTrig =
        function
        | Function(Cos, _)
        | Function(Sin, _)
        | Function(Tan,_)
        | Function(Acos, _)
        | Function(Asin,_)
        | Function(Atan,_)
         ->
            true
        | _ -> false

    let private integerPowerLimit = 100_000N

    /// The most terms that simplify writes out for a sum or product over a range.
    let unrollTermLimit = 10_000I

    /// Simplify writes out a sum or product over lo..hi when both bounds are integers and the
    /// inclusive count hi - lo + 1 is at most unrollTermLimit. Any other range stays held.
    let unrollsRange (lo: BigRational) (hi: BigRational) =
        lo.IsInteger && hi.IsInteger && hi - lo + 1N <= BigRational.FromBigInt unrollTermLimit

    let private simplifyIntegerPower (baseValue : BigRational) (exponent : BigRational) =
        if exponent.IsZero || baseValue = 1N then 1Q
        elif baseValue.IsZero then
            if exponent.IsNegative then ComplexInfinity else 0Q
        elif baseValue = -1N then
            if exponent.Numerator.IsEven then 1Q else -1Q
        elif BigRational.Abs exponent <= integerPowerLimit then
            Expression.FromRational(BigRational.Pow(baseValue, int exponent))
        else
            Power(Number baseValue, Number exponent)

    /// <summary>
    /// Attempts to simplify a square root expression by extracting perfect-square factors.
    /// </summary>
    /// <remarks>
    /// Extracts square factors from integers via <see cref="splitIntegerSquareRoot"/> and from
    /// known-real powers using the scoped real-domain classifier, keeping
    /// unknown-domain powers inside the radical. Returns <see cref="None"/> when nothing extracts.
    /// </remarks>
    let private simplifySquareRoot classifyBase simplifySub (expr : Expression) =
        let extractSquarePower originalBase (n : bigint) =
            let baseExpr = simplifySub originalBase
            let half = n / 2I
            let remainder = if n.IsEven then 1Q else baseExpr
            let powerOf e exp =
                if exp = 1I then e
                else
                    match e with
                    | Number baseValue -> simplifyIntegerPower baseValue (BigRational.FromBigInt exp)
                    | _ -> e ** Operators.fromInteger exp
            match classifyBase originalBase baseExpr with
            | NumberProperties.Expression.NonNegativeReal -> powerOf baseExpr half, remainder, true
            | NumberProperties.Expression.Real ->
                let extracted =
                    match baseExpr with
                    | Number baseValue -> simplifyIntegerPower (abs baseValue) (BigRational.FromBigInt half)
                    | _ when half.IsEven -> powerOf baseExpr half
                    | _ -> powerOf (abs baseExpr) half
                extracted, remainder, true
            | NumberProperties.Expression.Unknown -> 1Q, Power(baseExpr, Operators.fromInteger n), false
        match expr with
        | Power(Power(b, Number n), half) when half = 1Q / 2Q && n.IsInteger && n > 1N ->
            let extracted, remainder, changed = extractSquarePower b n.Numerator
            if not changed then None
            elif remainder = 1Q then Some extracted
            else Some(extracted * sqrt remainder)
        | Power(x, half) when half = 1Q / 2Q ->
            match Structure.productToIntConstantsAndVars x with
            | None -> None
            | Some(intExpr, nonIntFactors) ->
                let intCoeff =
                    match intExpr with
                    | Number r when r.IsInteger -> r.Numerator
                    | _ -> 1I
                if intCoeff.IsZero then Some 0Q
                else
                    let intOut, intIn = splitIntegerSquareRoot (abs intCoeff)
                    let outFactors, inFactors, anyFactorChanged =
                        nonIntFactors
                        |> groupPowers id
                        |> List.fold (fun (outs, ins, changed) factor ->
                            match factor with
                            | Power(b, Number n) when n.IsInteger && n > 1N ->
                                let o, i, c = extractSquarePower b n.Numerator
                                o :: outs, i :: ins, changed || c
                            | other -> 1Q :: outs, simplifySub other :: ins, changed) ([], [], false)
                    if intOut <= 1I && not anyFactorChanged then None
                    else
                        let outExpr =
                            outFactors
                            |> List.rev
                            |> List.fold (*) (Operators.fromInteger intOut)
                        let signedIntIn = if intCoeff < 0I then -intIn else intIn
                        let inExpr =
                            inFactors
                            |> List.rev
                            |> List.fold (*) (Operators.fromInteger signedIntIn)
                        if inExpr = 1Q then Some outExpr
                        else Some(outExpr * sqrt inExpr)
        | _ -> None

    /// <summary>
    /// Flattens nested sum or product nodes by collecting inner elements into the outer list.
    /// </summary>
    /// <param name="test">Predicate to identify nested sum/product nodes.</param>
    /// <param name="l">List of subexpressions to flatten.</param>
    /// <returns>A flattened list with inner elements collected to the top level.</returns>
    let internal collectNestedSumOrProduct test l =
        let innersums, rest = List.partition test l
        let ls = List.collect Structure.toList innersums
        ls @ rest

    /// <summary>
    /// Performs a lightweight simplification pass on the expression tree.
    /// </summary>
    /// <remarks>
    /// Simplifies single-element sums/products, evaluates integer powers of numbers,
    /// folds numeric floor and ceiling applications, removes multiplicative identity
    /// factors, and flattens nested sums/products.
    /// Does not perform trigonometric simplification or square root extraction.
    /// </remarks>
    /// <param name="x">Expression to simplify.</param>
    /// <returns>The simplified expression.</returns>
    let rec simplifyLite =
        function
        | Sum [ x ] | Product [ x ] -> simplifyLite x
        | Power(Number n, Number m) when m.IsInteger -> simplifyIntegerPower n m
        | Power(x, p) -> Power(simplifyLite x, simplifyLite p)
        | Product (n::rest) when n = 1Q -> simplifyLite (Product rest)
        | Product l ->
            Product
                (List.map simplifyLite
                     (collectNestedSumOrProduct isProduct l))
        | Sum l ->
            Sum
                (List.map simplifyLite
                     (collectNestedSumOrProduct isSum l))
        | FunctionN(Max, l) ->
            FunctionN(
                Max,
                (List.map simplifyLite
                     (collectNestedSumOrProduct isMinOrMax l)))
        | FunctionN(Min, l) ->
            FunctionN(
                Min,
                (List.map simplifyLite
                     (collectNestedSumOrProduct isMinOrMax l)))
        | FunctionN(fn, l) -> FunctionN(fn, List.map simplifyLite l)
        | Function(Floor, f) ->
            match simplifyLite f with
            | Number n -> ofBigInteger (BigRational.floor n)
            | Approximation (Real r) -> ofFloat (floorf r)
            | f' -> Operators.apply Floor f'
        | Function(Ceil, f) ->
            match simplifyLite f with
            | Number n -> ofBigInteger (BigRational.ceil n)
            | Approximation (Real r) -> ofFloat (ceilf r)
            | f' -> Operators.apply Ceil f'
        | Function(fn, f) -> Operators.apply fn (simplifyLite f)
        | x -> x

    let private noDomainEvidence _ = NumberProperties.Expression.Unknown

    /// <summary>
    /// Core simplification engine with configurable options for seal removal and square root simplification.
    /// </summary>
    /// <remarks>
    /// Applies a comprehensive set of algebraic rewriting rules including:
    /// <list type="bullet">
    /// <item><description>Zero/one power elimination</description></item>
    /// <item><description>Power of a power reduction</description></item>
    /// <item><description>Square root simplification via prime factorization</description></item>
    /// <item><description>Inverse function cancellation (e.g. cos(acos(x)) → x)</description></item>
    /// <item><description>Logarithmic simplifications (ln(e^x) → x, log_a(a^x) → x, etc.)</description></item>
    /// <item><description>Floor/ceiling evaluation for numbers</description></item>
    /// <item><description>Summation and product evaluation when <see cref="unrollsRange"/> accepts the bounds</description></item>
    /// <item><description>Trigonometric simplification via lookup table</description></item>
    /// </list>
    /// </remarks>
    /// <param name="lookup">Asserted real-domain evidence for the current scope.</param>
    /// <param name="removeseals">If true, removes <see cref="Id"/> seals (tags).</param>
    /// <param name="simplifysqrt">If true, attempts to simplify square roots.</param>
    /// <param name="fx">Expression to simplify.</param>
    /// <returns>The simplified expression.</returns>
    let rec private simplifyTree lookup removeseals simplifysqrt fx =
        let classifyReal = NumberProperties.Expression.classifyRealWith lookup

        let classifySquareBase originalBase simplifiedBase =
            NumberProperties.Expression.strongestRealDomain (lookup originalBase) (classifyReal simplifiedBase)

        let simplifyBody body =
            simplifyTree noDomainEvidence removeseals simplifysqrt body

        let rec simplifyLoop =
            function
            | Power(Number n, Number m) when m.IsInteger -> simplifyIntegerPower n m
            | Power(_, Number n) when n = 0N -> 1Q
            | Power(x, Number n) when n = 1N -> simplifyLoop x
            | Power(Number x, _) when x = 1N -> 1Q
            | Power(Product [ x ], n) | Power(Sum [ x ], n) ->
                simplifyLoop (Power(x, n))
            | Power(Number n, Number m) when n.IsZero && m.IsNegative -> ComplexInfinity
            | Power(Number n, _) when n = 0N -> 0Q
            | Power(Power(x, a), (Number b as exp)) when b.IsInteger ->
                simplifyLoop (Power(x, a * exp))
            | Power(Power(x, a), b)
                when classifyReal x = NumberProperties.Expression.NonNegativeReal
                     && classifyReal a = NumberProperties.Expression.NonNegativeReal ->
                simplifyLoop (Power(x, a * b))
            | Power(x, n) as expr when n = 1Q / 2Q && simplifysqrt ->
                match simplifySquareRoot classifySquareBase simplifyLoop expr with
                | Some x' -> x'
                | None -> Power(simplifyLoop x, n)
            | Power(x, (Number n as p)) when simplifysqrt && n.Denominator = 2I && abs n.Numerator <= 100_000I ->
                match simplifySquareRoot classifySquareBase simplifyLoop (sqrt x) with
                | Some x' -> x' ** Operators.fromInteger n.Numerator
                | None -> Power(simplifyLoop x, simplifyLoop p)
            | Power(a, FunctionN(Log,[b;c])) when a = b -> simplifyLoop c
            // |a|^2 -> a^2 when a is known real
            | Power(Function(Abs, x), Number n)
                when n = 2N && classifyReal x <> NumberProperties.Expression.Unknown ->
                simplifyLoop (x ** 2Q)
            | Power(Constant Constant.E, Function(Ln,x))
            | Function(Exp, Function(Ln, x)) -> simplifyLoop x
            | Power(Constant Constant.E, ExpOfIntegerLog r)
            | Function(Exp, ExpOfIntegerLog r) -> r
            | Power(x, n) -> Power(simplifyLoop x, simplifyLoop n)
            | Interval(a,b) -> interval (simplifyLoop a) (simplifyLoop b)
            | Function(Function.Cos, Function(Acos, x))
            | Function(Function.Acos, Function(Cos, x)) -> simplifyLoop x
            | Function(Ln, Power(Constant Constant.E, x))
            | Function(Ln, Function(Exp, x)) -> simplifyLoop x
            | Function(Floor, Number n) -> ofBigInteger (BigRational.floor n)
            | Function(Floor, Approximation (Real r)) -> ofFloat (floorf r)
            | Function(Ceil, Number n) -> ofBigInteger (BigRational.ceil n) 
            | Function(Ceil, Approximation (Real r)) -> ofFloat (ceilf r)
            | Function (Fac, Number n)  when n = 0N -> 1Q
            | Function(Ceil, IntervalF i) -> intervalF (ceilf i.Infimum) (ceilf i.Supremum)
            | Function(Floor, IntervalF i) -> intervalF (floorf i.Infimum) (floorf i.Supremum) 
            | Function(Floor, Interval (a,b)) -> interval (simplifyLoop (floor a)) (simplifyLoop (floor b))
            | Function(Ceil, Interval (a,b)) -> interval (simplifyLoop (ceil a)) (simplifyLoop (ceil b))
            | FunctionN(Log, [_;n]) when n = 1Q -> 0Q
            | FunctionN(Log, [a;Power(b,x)]) when a = b -> simplifyLoop x 
            | FunctionN(Log, [a;b]) when a = b -> 1Q
            | FunctionN(Log, [b;Number n]) -> ln (Number n) / (ln (simplifyLoop b))
            | Function(f,x) when Trigonometry.isTrigonometricFunction f ->
                Trigonometry.simplifyWithTable (Function(f, (simplifyLoop x)))
            | Function(f, x) -> Operators.apply f (simplifyLoop x)
            | IsFunctionExpr(_,_, (IsNumber _ as n)) -> simplifyBody n
            | IsDerivative(_, IsFunctionExpr(Identifier(Symbol fname),x,e),dx) ->
                Fn.fxn fname x (diff dx (simplifyBody e))
            | FunctionN(Derivative, [FunctionN(SumOver,fx::exprs);dx]) ->
                FunctionN(SumOver,FunctionN(Derivative, [fx;dx])::exprs)
            | FunctionN((Piecewise | LessThan | LessThanOrEqual | GreaterThan | GreaterThanOrEqual
                        | Equal | NotEqual | And | Or | Not) as f, l) ->
                Operators.applyN f (List.map simplifyLoop l)
            | FunctionN((SumOver | ProductOver) as f, [ fx; var; a; b ]) as expr ->
                match simplifyLoop a, simplifyLoop b with
                | Number n, Number m when unrollsRange n m ->
                    match f with
                    | SumOver ->
                        List.sum [ for i in n .. m -> replaceSymbolWith (Number i) var fx ] |> simplifyLoop
                    | ProductOver ->
                        List.reduce (*) [ for i in n .. m -> replaceSymbolWith (Number i) var fx ] |> simplifyLoop
                    | _ -> expr
                | a', b' -> FunctionN(f, [simplifyBody fx; var; a'; b' ])
            | FunctionN(Integral, [ fx; var; a; b ]) ->
                FunctionN(Integral, [ simplifyBody fx; simplifyBody var; simplifyLoop a; simplifyLoop b ])
            | FunctionN((SumOver | ProductOver | Integral) as f, ([ _; _ ] as args))
            | FunctionN(Func as f, ([ _; _; _ ] as args)) ->
                FunctionN(f, List.map simplifyBody args)
            | FunctionN(Choose,[_ ;IsInteger k]) when k = 0Q -> 1Q
            | FunctionN(Choose,[n; IsInteger k]) when k = 1Q -> n
            | FunctionN(Choose,[AsBigInteger n; AsBigInteger k]) -> Combinatorics.chooseN n k
            | FunctionN(f, l) -> FunctionN(f, List.map simplifyLoop l)
            | Product [] -> 1Q
            | Sum [] -> 0Q
            | Sum [ x ] | Product [ x ] -> simplifyLoop x
            | Product (n::rest) when n = 1Q -> simplifyLoop (Product rest)
            | Product l -> List.map simplifyLoop l |> List.fold (*) 1Q
            | Id (x,strtag) when strtag = "" || removeseals -> simplifyLoop x
            | Sum l -> List.map simplifyLoop l |> List.sum
            | Tupled l -> Tupled (List.map simplifyLoop l)
            | IntervalF i when i.Infimum = i.Supremum -> ofFloat i.Infimum
            | Interval(a,b) when a = b -> a
            | x -> x
        // exp(n*ln a) = a^n on the principal branch for an integer n and a finite a. An infinite a keeps
        // the exponential: exp(3*ln(-infinity)) is +infinity, but (-infinity)^3 is -infinity. A negative n
        // needs a nonzero number a, because at a = 0 the power is complex infinity and the exponential is
        // +infinity. |n| stays within the exact-power bound above, so Algebraic.expand never casts a larger
        // exponent to int.
        and (|ExpOfIntegerLog|_|) = function
            | Product [ Number n; Function(Ln, a) ] when n.IsInteger && BigRational.Abs n <= integerPowerLimit ->
                match simplifyLoop a with
                | Undefined | PositiveInfinity | NegativeInfinity | ComplexInfinity -> None
                | Approximation (Real r) when not (Double.IsFinite r) -> None
                | Approximation (Complex c) when not (Numerics.Complex.IsFinite c) -> None
                | Number m as a' when m <> 0N -> Some (a' ** Number n)
                | a' when n > 0N -> Some (a' ** Number n)
                | _ -> None
            | _ -> None
        simplifyLoop fx

    let internal simplifyaux removeseals simplifysqrt fx =
        simplifyTree noDomainEvidence removeseals simplifysqrt fx
        |> Rational.reduce
    
    /// <summary>
    /// Simplifies an expression using the default rules: seals retained, square root simplification enabled.
    /// </summary>
    /// <param name="e">Expression to simplify.</param>
    /// <returns>The simplified expression.</returns>
    let simplify e = simplifyaux false true e

    /// <summary>Simplifies an expression under the supplied propositions.</summary>
    let simplifyWithAssumptions assumptions e =
        let intervals = Equations.assumptionIntervals assumptions
        let lookup expr =
            match intervals.TryFind expr with
            | Some interval when Equations.InEquality.intervalNonnegative interval ->
                NumberProperties.Expression.NonNegativeReal
            | Some _ -> NumberProperties.Expression.Real
            | None -> NumberProperties.Expression.Unknown

        simplifyTree lookup false true e
        |> Rational.reduce
    
    /// <summary>
    /// Gives each polynomial in the base of a negative power one spelling.
    /// </summary>
    /// <remarks>
    /// The bases of powers with a negative Number exponent are grouped by expanded form
    /// (<see cref="Algebraic.expand"/>). The representative of a group is the narrowest of the
    /// group's spellings and the expansion, and a tie goes to the expansion. Every other spelling in
    /// the group is replaced by the representative at every occurrence. A base with a number as the
    /// expansion therefore becomes the number. The replacement continues into the children of the
    /// representative and terminates, because no representative is a replaced spelling.
    /// </remarks>
    let private unifyNegativePowerBases e =
        let representatives =
            e
            |> Structure.collectAllDistinct (function
                | Power (b, Number n) when n.IsNegative -> Some b
                | _ -> None)
            |> List.groupBy Algebraic.expand
            |> List.collect (fun (expansion, spellings) ->
                let representative = List.minBy Structure.width (expansion :: spellings)
                [ for s in spellings do if s <> representative then s, representative ])
            |> dict
        // Rebuild FunctionN directly so this pass only rewrites its arguments.
        // Structure.map uses smart constructors that could turn (x = x) into 1.
        let rec unify x =
            match representatives.TryGetValue x with
            | true, representative -> descend representative
            | false, _ -> descend x
        and descend = function
            | FunctionN (fn, xs) -> FunctionN (fn, List.map unify xs)
            | x -> Structure.map unify x
        if representatives.Count = 0 then e else unify e

    /// <summary>
    /// Performs a full simplification pass including seal removal, rationalization, and algebraic expansion.
    /// </summary>
    /// <remarks>
    /// The pipeline consists of:
    /// <list type="number">
    /// <item><description><see cref="simplifyLite"/> — lightweight structural clean-up</description></item>
    /// <item><description>Two passes of <see cref="simplifyaux"/> with seal removal and sqrt simplification enabled</description></item>
    /// <item><description><see cref="unifyNegativePowerBases"/> — one spelling per polynomial in a denominator</description></item>
    /// <item><description><see cref="Rational.rationalize"/> — rational number normalization</description></item>
    /// <item><description><see cref="Algebraic.expand"/> — expands products of sums</description></item>
    /// </list>
    /// </remarks>
    /// <param name="e">Expression to simplify.</param>
    /// <returns>The fully simplified expression.</returns>
    let fullSimplify e =
        e
        |> simplifyLite
        |> repeat 2 (simplifyaux true true)
        |> unifyNegativePowerBases
        |> Rational.rationalize
        |> Algebraic.expand

    /// <summary>
    /// Alias for <see cref="fullSimplify"/>.
    /// </summary>
    let fullsimplify e = fullSimplify e

    /// <summary>
    /// Performs an even more thorough simplification by first applying trigonometric simplification,
    /// then running <see cref="fullSimplify"/>.
    /// </summary>
    /// <param name="e">Expression to simplify.</param>
    /// <returns>The fully simplified expression with trigonometric reductions applied.</returns>
    let fullerSimplify e =
        Trigonometry.simplify e
        |> fullSimplify
        
    /// <summary>
    /// Replaces occurrences of an expression within a formula, with optional auto-simplification.
    /// </summary>
    /// <remarks>
    /// Performs a recursive structural replacement walking the expression tree.
    /// Supports compound expression matching within <see cref="Sum"/> and <see cref="Product"/>
    /// nodes by treating the target expression as a subset of the child list.
    /// </remarks>
    /// <param name="autosimplify">If true, applies <see cref="simplify"/> to the result.</param>
    /// <param name="replacement">A function mapping the matched expression to a replacement.</param>
    /// <param name="expressionToFind">The expression pattern to search for.</param>
    /// <param name="formula">The expression in which to perform replacements.</param>
    /// <returns>The formula with replacements applied (and optionally simplified).</returns>
    let replaceWithAux autosimplify replacement expressionToFind formula =
        let tryReplaceCompoundExpression replacement
            (expressionToFindContentSet : Hashset<_>) (expressionList : _ list) =
            let expressionListSet = Hashset expressionList
            if expressionToFindContentSet.IsSubsetOf expressionListSet then
                expressionListSet.SymmetricExceptWith expressionToFindContentSet
                replacement expressionToFind :: List.ofSeq expressionListSet
            else expressionList

        let expressionToFindContentSet = Hashset(Structure.toList expressionToFind)

        let rec iterReplaceIn =
            function
            | Identifier _ as var when var = expressionToFind -> replacement var
            | FunctionN _ | Power _ | Function _ | Number _ | Approximation _ | Constant _ as expr
                when expr = expressionToFind -> replacement expr
            | Id (x,strtag) -> Id (iterReplaceIn x,strtag)
            | Definition(a,b, _) -> Definition(iterReplaceIn a, iterReplaceIn b, "")
            | Generic(a,ty) -> Generic(iterReplaceIn a, ty)
            | Power(p, n) -> Power(iterReplaceIn p, iterReplaceIn n)
            | Function(f, fx) -> Function(f, iterReplaceIn fx)
            | Product l ->
                Product
                    (l |> List.map iterReplaceIn
                       |> (tryReplaceCompoundExpression replacement expressionToFindContentSet))
            | Sum l ->
                Sum
                    (l |> List.map iterReplaceIn
                       |> (tryReplaceCompoundExpression replacement expressionToFindContentSet))
            | FunctionN(Probability, s::x::rest) -> FunctionN(Probability, s::iterReplaceIn x::rest)
            | Products (fx,var,start, stop) -> products (iterReplaceIn var) start stop (iterReplaceIn fx)
            | Summation (fx,var,start, stop) -> summation (iterReplaceIn var) start stop (iterReplaceIn fx)
            | FunctionN(fn, l) ->
                FunctionN (fn, List.map iterReplaceIn l)
            | Tupled l -> Tupled (List.map iterReplaceIn l)
            | x -> x
        let newexpr = iterReplaceIn (simplifyLite formula)
        if autosimplify then simplify newexpr else newexpr

    /// <summary>
    /// Replaces occurrences of an expression within a formula using a function and auto-simplifies.
    /// </summary>
    /// <param name="replacement">A function mapping a matched expression to its replacement.</param>
    /// <param name="expressionToReplace">The expression to search for.</param>
    /// <param name="formula">The formula to perform replacements in.</param>
    /// <returns>The formula with replacements applied and simplified.</returns>
    let replaceWith replacement expressionToReplace formula =
        replaceWithAux true replacement expressionToReplace formula

    /// <summary>
    /// Replaces occurrences of an expression with a static replacement value.
    /// </summary>
    /// <remarks>
    /// Convenience wrapper around <see cref="replaceWith"/> that takes a constant expression
    /// as the replacement instead of a function.
    /// </remarks>
    /// <param name="replacement">The static expression to substitute.</param>
    /// <param name="expressionToReplace">The expression to search for.</param>
    /// <param name="formula">The formula to perform replacements in.</param>
    /// <returns>The formula with replacements applied and simplified.</returns>
    let replaceExprWith replacement expressionToReplace formula =
        replaceWith (konst replacement) expressionToReplace formula

    /// <summary>
    /// Applies a sequence of replacements to a formula, each using a function-based replacement.
    /// </summary>
    /// <param name="expressionsToReplace">A list of (target, replacement function) pairs.</param>
    /// <param name="formula">The formula to perform replacements in.</param>
    /// <returns>The formula with all replacements applied sequentially.</returns>
    let replaceWithFns expressionsToReplace formula =
        let rec loop f =
            function
            | [] -> f
            | (x,replacement)::xs -> loop (replaceWith replacement x f) xs
        loop formula expressionsToReplace 

    /// <summary>
    /// Applies a sequence of static expression replacements to a formula.
    /// </summary>
    /// <remarks>
    /// Convenience wrapper around <see cref="replaceWithFns"/> that converts each (target, replacement) pair
    /// to use a constant replacement function. All replacements are applied sequentially.
    /// </remarks>
    /// <param name="expressionsToFind">A list of (target, replacement) pairs.</param>
    /// <param name="formula">The formula to perform replacements in.</param>
    /// <returns>The formula with all replacements applied and simplified.</returns>
    let replace expressionsToFind formula = replaceWithFns (List.map (fun (e, r) -> e, konst r) expressionsToFind) formula

    /// <summary>
    /// Applies a sequence of function-based replacements to a formula without auto-simplification.
    /// </summary>
    /// <param name="expressionsToFind">A list of (target, replacement function) pairs.</param>
    /// <param name="formula">The formula to perform replacements in.</param>
    /// <returns>The formula with replacements applied (no simplification).</returns>
    let replaceNoSimplifyFn expressionsToFind formula =
        let rec loop f =
            function
            | [] -> f
            | (x,replacement)::xs -> loop (replaceWithAux false replacement x f) xs
        loop formula expressionsToFind

    /// <summary>
    /// Applies a sequence of static expression replacements to a formula without auto-simplification.
    /// </summary>
    /// <param name="expressionsToFind">A list of (target, replacement) pairs.</param>
    /// <param name="formula">The formula to perform replacements in.</param>
    /// <returns>The formula with replacements applied (no simplification).</returns>
    let replaceNoSimplify expressionsToFind formula = replaceNoSimplifyFn (List.map (fun (e, r) -> e, konst r) expressionsToFind) formula

    /// <summary>
    /// Determines whether an expression contains a specific subexpression.
    /// </summary>
    /// <remarks>
    /// Performs a recursive structural search of the expression tree. Supports compound expression
    /// matching within <see cref="Sum"/> and <see cref="Product"/> nodes by checking whether the
    /// target expression's top-level components form a subset of the node's children.
    /// </remarks>
    /// <param name="expressionToFind">The expression to search for.</param>
    /// <param name="formula">The formula to search within.</param>
    /// <returns>True if <paramref name="expressionToFind"/> is found in <paramref name="formula"/>.</returns>
    let contains expressionToFind formula =
        let tryFindCompoundExpression (expressionToFindContentSet : Hashset<_>)
            (expressionList : _ list) =
            let expressionListSet = Hashset expressionList
            expressionToFindContentSet.IsSubsetOf expressionListSet

        let expressionToFindContentSet = Hashset(Structure.toList expressionToFind)

        let rec iterFindIn =
            function
            | Identifier _ as var when var = expressionToFind -> true
            | Definition(a,b, _)
            | Power(a, b) as expr ->
                expr = expressionToFind || iterFindIn a || iterFindIn b
            | Generic(fx,_)
            | Id (fx, _)
            | Function(_, fx) as fn -> fn = expressionToFind || iterFindIn fx
            | Product l as prod ->
                prod = expressionToFind
                || tryFindCompoundExpression expressionToFindContentSet l
                || (List.exists iterFindIn l)
            | Sum l as sum ->
                sum = expressionToFind
                || tryFindCompoundExpression expressionToFindContentSet l
                || (List.exists iterFindIn l)
            | FunctionN(_, l) as func ->
                func = expressionToFind
                || (List.exists iterFindIn l)
            | _ -> false
        iterFindIn (simplifyLite formula)


    /// <summary>
    /// Removes all occurrences of a symbol from the expression tree.
    /// </summary>
    /// <remarks>
    /// Recursively walks the expression and removes any node matching <paramref name="x"/>.
    /// For <see cref="Sum"/>, <see cref="Product"/>, and <see cref="FunctionN"/> nodes,
    /// the removed entry is simply omitted from the result. Returns <see cref="None"/>
    /// if the symbol was the only element in a compound expression.
    /// </remarks>
    /// <param name="x">The symbol expression to remove.</param>
    /// <returns>An expression with the symbol removed, wrapped in <c>Some</c>; or <see cref="None"/> if the result would be empty.</returns>
    let rec removeSymbol x =
        function
        | Identifier _ as var when var = x -> None
        | Id (e,strtag) -> removeSymbol x e |> Option.map (fun f -> Id(f,strtag))
        | Generic(e, ty) -> removeSymbol x e |> Option.map (fun f -> Generic(f,ty))
        | Definition(a,b, _) ->
            maybe {
                let! a' = removeSymbol x a
                let! b' = removeSymbol x b
                return Definition(a', b', "")}
        | Power(f, n) ->
            maybe {
                let! g = removeSymbol x f
                let! m = removeSymbol x n
                return Power(g, m)}
        | Function(fn, f) ->
            removeSymbol x f |> Option.map (fun g -> Function(fn, g))
        | Product l ->
            Product
                (List.map (removeSymbol x) l
                 |> List.filterMap Option.isSome Option.get) |> Some
        | Sum l ->
            Sum
                (List.map (removeSymbol x) l
                 |> List.filterMap Option.isSome Option.get) |> Some
        | FunctionN(fn, l) ->
            match List.map (removeSymbol x) l
                 |> List.filterMap Option.isSome Option.get with
            | [] -> None
            | nl -> FunctionN (fn, nl) |> Some
        | x -> Some x

    /// <summary>
    /// Removes all occurrences of a symbol from an expression by substituting with a placeholder and then filtering.
    /// </summary>
    /// <remarks>
    /// Uses <see cref="replaceWith"/> to substitute the target symbol with a unique placeholder,
    /// then <see cref="removeSymbol"/> to strip the placeholder from the tree.
    /// </remarks>
    /// <param name="x">The symbol expression to remove.</param>
    /// <param name="f">The expression to remove symbols from.</param>
    /// <returns>An expression with all occurrences of <paramref name="x"/> removed, wrapped in <c>Some</c>; or <see cref="None"/> if empty.</returns>
    let remove x f =
        let placeholder = Operators.symbol "!__PLACE_HOLDER__!"
        //let replaced = replaceWith placeholder x f
        let replaced = replaceWith (konst placeholder) x f
        removeSymbol placeholder replaced

    /// <summary>
    /// Recursively finds all variable identifiers in an expression.
    /// </summary>
    /// <remarks>
    /// Traverses the expression tree and collects every <see cref="Identifier"/> node as well as
    /// parameter variables from <c>IsFunctionExprAny</c> patterns. Uses a <c>Hashset</c> to
    /// ensure distinct results.
    /// </remarks>
    /// <returns>A <c>Hashset</c> of all distinct variable <see cref="Identifier"/> expressions found.</returns>
    let rec findVariables =
        function
        | Identifier _ as var -> Hashset([ var ])
        | Definition(a,b,_)
        | Power(a, b) -> findVariables a |> Hashset.union (findVariables b)
        | IsFunctionExprAny(_,x,Some b) -> Hashset([x]) |> Hashset.union (findVariables b)
        | IsFunctionExprAny(_,x,_) -> Hashset([x])
        | Product l | Sum l | FunctionN(_, l) | Tupled l ->
            Hashset(Seq.collect findVariables l)
        | Generic(x,_)
        | Id (x, _)
        | Function(_, x) -> findVariables x
        | _ -> Hashset []

    /// <summary>
    /// Counts occurrences of each variable identifier in an expression.
    /// </summary>
    /// <remarks>
    /// Traverses the expression tree and tallies every <see cref="Identifier"/> node, returning
    /// a dictionary mapping each variable to its occurrence count.
    /// </remarks>
    /// <param name="expr">The expression to analyze.</param>
    /// <returns>A dictionary of variable-to-count mappings.</returns>
    let countVariables expr = 
        let counts = Dict.ofSeq []
        let rec docount = function
            | Identifier _ as v ->  
                counts.ExpandElseAdd(v, (+) 1, 1)
            | Definition(a,b,_) | Power(a, b) ->
                docount a  
                docount b
            | IsFunctionExprAny(_,x,Some b) ->
                counts.ExpandElseAdd (x, (+) 1, 1)
                docount b
            | IsFunctionExprAny(_,x,_) ->
                counts.ExpandElseAdd (x, (+) 1, 1)
            | Product l | Sum l | FunctionN(_, l) | Tupled l ->
                l |> Seq.iter docount
            | Generic(x,_)  | Id (x,_) | Function(_, x) -> 
                docount x
            | _ -> ()

        docount expr 
        counts

    /// <summary>
    /// Gets the first variable identifier found in an expression.
    /// </summary>
    /// <param name="x">The expression to search.</param>
    /// <returns>The first <see cref="Identifier"/> expression encountered during traversal.</returns>
    let getFirstVariable x = Seq.head (findVariables x)

    /// <summary>
    /// Determines whether an expression is linear in a given variable.
    /// </summary>
    /// <remarks>
    /// Checks that the expression is a polynomial in <paramref name="x"/> with degree exactly 1.
    /// </remarks>
    /// <param name="x">The variable to test linearity against.</param>
    /// <param name="f">The expression to test.</param>
    /// <returns>True if <paramref name="f"/> is linear in <paramref name="x"/>.</returns>
    let isLinearIn x f =
        Polynomial.isPolynomial x f && (Polynomial.degree x f).ToFloat().Value = 1.

    /// <summary>
    /// Rewrites the expression in terms of its negation, pulling out a factor of -1.
    /// </summary>
    /// <remarks>
    /// Multiplies the expression by -1, expands, and multiplies by -1 again to maintain equality.
    /// Example: <c>-a - b</c> becomes <c>-1 * (a + b) = -(a+b)</c>.
    /// Useful for cancelling terms in some contexts.
    /// </remarks>
    /// <param name="e">The expression to transform.</param>
    /// <returns>The expression with -1 factored out.</returns>
    let extractNegativeOne e =
        -1Q * (Algebraic.expand (e * -1Q) )

    /// <summary>
    /// Determines whether an expression is linear in all of the given variables.
    /// </summary>
    /// <remarks>
    /// Checks that each term in the expression depends on exactly one of the specified variables,
    /// and that the expression is linear in each variable individually.
    /// </remarks>
    /// <param name="vars">The list of variables to test against.</param>
    /// <param name="f">The expression to test.</param>
    /// <returns>True if <paramref name="f"/> is linear in all <paramref name="vars"/>.</returns>
    let isLinear vars f =
        Structure.toList f
        |> List.forall (fun es ->
            let vs = findVariables es
            let cs = vars |> List.filter vs.Contains
            cs.Length = 1)
        && vars |> List.forall (fun x -> isLinearIn x f)

    /// <summary>
    /// Checks structurally whether every integer coefficient in an expression is divisible by some factor.
    /// </summary>
    /// <remarks>
    /// "Certainly" here means provable from the expression's tree structure alone — it inspects
    /// numeric coefficients without evaluating variables. For atomic expressions, tests the coefficient
    /// directly. For <see cref="Sum"/> expressions, all terms must individually pass.
    /// <para/>
    /// Examples:
    /// <c>isCertainlyEven (6*x + 4*y)</c> → true (coefficients 6 and 4 are both even)
    /// <c>isCertainlyEven (6*x + 3*y)</c> → false (3 is not even)
    /// <c>isCertainlyEven (x + y)</c> → false (no numeric coefficients to check)
    /// </remarks>
    /// <param name="tester">A predicate of the form <c>int -> bool</c>, applied to each integer
    /// coefficient found in the expression tree. Must test whether the coefficient is a multiple
    /// of some number — i.e. return <c>true</c> when <c>n % k = 0</c> for a chosen <c>k</c>.
    /// Valid shapes: <c>(xIsMultipleOfy k)</c> or equivalently <c>(fun n -> n % k = 0)</c>.</param>
    /// <param name="f">The expression to test.</param>
    /// <returns>True if the expression is a multiple satisfying the tester.</returns>
    let isCertainlyMultiple tester f =
        let isMultiple =
            function
            | Number n -> n.IsInteger && tester (int n)
            | Product(Number p :: ps) -> p.IsInteger && tester (int p)
            | _ -> false
        match f with
        | f when isMultiple f -> true
        | Sum l -> List.forall isMultiple l
        | _ -> false

    /// <summary>
    /// Determines whether an expression is certainly an even multiple of 2.
    /// </summary>
    let isCertainlyEven = isCertainlyMultiple (xIsMultipleOfy 2)

    /// <summary>
    /// Determines whether an expression is certainly odd (not an even multiple of 2).
    /// </summary>
    let isCertainlyOdd = isCertainlyEven >> not

    /// <summary>
    /// Determines whether an expression is a rational function in a given variable.
    /// </summary>
    /// <remarks>
    /// An expression is a rational function if both its numerator and denominator
    /// (obtained via <see cref="Rational.numerator"/> and <see cref="Rational.denominator"/>)
    /// are polynomials in <paramref name="var"/>. If the denominator is 1, only the numerator
    /// is checked.
    /// </remarks>
    /// <param name="var">The variable to test against.</param>
    /// <param name="f">The expression to test.</param>
    /// <returns>True if <paramref name="f"/> is a rational function in <paramref name="var"/>.</returns>
    let isRationalFunction var f =
        let num, den = Rational.numerator f, Rational.denominator f
        if den = 1Q then Polynomial.isPolynomial var f
        else Polynomial.isPolynomial var num && Polynomial.isPolynomial var den

    /// <summary>
    /// Evaluates a constant function to its floating-point representation when possible.
    /// </summary>
    /// <remarks>
    /// For <c>RealConstant</c> or <see cref="Function"/> expressions that evaluate to a
    /// floating-point number, converts them to an <see cref="Approximation"/> node.
    /// Returns the original expression unchanged if evaluation is not possible.
    /// </remarks>
    let evaluateFunction = function
        | RealConstant _
        | Function _ as f -> Option.defaultValue f (Option.map ofFloat (Expression.toFloat f))
        | x -> x
    
    /// <summary>
    /// Converts a numeric expression to a <see cref="BigRational"/> value.
    /// </summary>
    /// <remarks>
    /// Applies trigonometric simplification and standard simplification, then extracts
    /// the <see cref="Number"/> value. Throws if the expression does not evaluate to a number.
    /// </remarks>
    /// <param name="e">The expression to convert.</param>
    /// <returns>The corresponding <see cref="BigRational"/> value.</returns>
    /// <exception cref="System.Exception">Thrown when the expression is not a number.</exception>
    let toRational e =
        let e' = Trigonometry.simplify e |> simplify
        match e' with
        | Number(n) -> n
        | _ ->
            failwith
                (sprintf "not a number : %s => %s | %A" (e.ToFormattedString())
                     (e'.ToFormattedString()) e') 
     
    /// <summary>
    /// Determines whether an expression is numeric or an allowed variable.
    /// </summary>
    /// <remarks>
    /// Recursively checks whether the expression consists only of numbers, functions of numbers,
    /// or variables whose names are in the allowed set (including <see cref="Desc.Names"/>).
    /// </remarks>
    /// <param name="keepVars">Predicate to determine which variable names to allow.</param>
    /// <returns>True if the expression is entirely numeric or composed of allowed variables.</returns>
    let isNumericOrVariable keepVars x =
        let keep s =
            keepVars s
            || Desc.Names.Contains s
        let rec exprTest =
            function
            | Identifier(Symbol s) when keep s -> true
            | IsNumber _ -> true
            | Function (_, IsNumber _) -> true
            | Function (_, Identifier (Symbol s)) -> keep s
            | Function (_, x) -> exprTest x
            | Power(a,b) as x -> Expression.isNumber x || (exprTest a && exprTest b)
            | Product l
            | Sum l
            | FunctionN(_, l) -> List.forall exprTest l
            | _ -> false
        exprTest x 

    /// <summary>
    /// Converts a numeric expression to a floating-point expression.
    /// </summary>
    /// <param name="e">The expression to convert.</param>
    /// <returns>An <see cref="Approximation"/> expression if the value is numeric, otherwise the original expression.</returns>
    let evalToDecimal e =
        match (NumberProperties.Expression.toFloat e) with
        | None -> e
        | Some x -> ofFloat x

    /// <summary>
    /// Converts a numeric expression to a floating-point expression with a transformation applied.
    /// </summary>
    /// <param name="f">Transformation function to apply to the float value.</param>
    /// <param name="e">The expression to convert.</param>
    /// <returns>An <see cref="Approximation"/> expression with <paramref name="f"/> applied, or the original expression.</returns>
    let evalToDecimalFn f e =
        match (NumberProperties.Expression.toFloat e) with
        | None -> e
        | Some x -> ofFloat (f x) 
          
    /// <summary>
    /// Evaluates an expression numerically with optional variable substitutions.
    /// </summary>
    /// <remarks>
    /// Substitutes the given variable mappings, applies <see cref="fullSimplify"/>, and checks
    /// whether the result is fully numeric (or composed of allowed variables via <paramref name="keepVars"/>).
    /// </remarks>
    /// <param name="keepVars">Predicate to allow specific variable names in the result.</param>
    /// <param name="vars">Sequence of (target, replacement) pairs for symbol substitution.</param>
    /// <param name="x">The expression to evaluate.</param>
    /// <returns>The evaluated expression wrapped in <c>Some</c> if valid, or <see cref="None"/>.</returns>
    let evalToNumericOrVars keepVars vars x =
        let v = replaceSymbols vars x |> fullSimplify
        if isNumericOrVariable keepVars v then Some v
        else None

    /// <summary>
    /// Evaluates an expression numerically by substituting variables, allowing physics concepts.
    /// </summary>
    /// <remarks>
    /// Convenience wrapper around <see cref="evalToNumericOrVars"/> that disallows arbitrary variables
    /// but permits physics-related symbols from <see cref="Desc.Names"/>.
    /// </remarks>
    /// <param name="vars">Sequence of (target, replacement) pairs for symbol substitution.</param>
    /// <param name="x">The expression to evaluate.</param>
    /// <returns>The evaluated expression wrapped in <c>Some</c> if valid, or <see cref="None"/>.</returns>
    let evalToNumeric vars x = evalToNumericOrVars (konst false) vars x
      
    /// <summary>
    /// Replaces subexpressions at a given depth with indexed variables of the form <c>var_i</c>.
    /// </summary>
    /// <remarks>
    /// Useful for coarsening an expression by abstracting away fine-grained structure into
    /// placeholder variables at a specified depth.
    /// </remarks>
    /// <param name="var">The base variable expression to use as a prefix.</param>
    /// <param name="depth">The depth at which to replace subexpressions.</param>
    /// <param name="e">The expression to coarsen.</param>
    /// <returns>The coarsened expression with indexed placeholder variables.</returns>
    let coarsen (var:Expression) depth e =
        let mutable i = -1
        Structure.mapAtDepth depth (fun _ -> i <- i + 1; sub var (ofInteger i)) e

    /// <summary>
    /// Computes a dot product with held terms to prevent simplification.
    /// </summary>
    /// <remarks>
    /// Holds both arguments and multiplies them, preventing automatic algebraic simplification.
    /// Useful for keeping vector-type variables from mixing with scalar expressions.
    /// </remarks>
    let dot a b = Utils.dot a b

    /// <summary>
    /// Rewrites a^(n/2) as sqrt(a)^n, using <see cref="hold"/> to prevent auto-simplification.
    /// </summary>
    /// <remarks>
    /// A cosmetic transformation that converts rational exponent notation into explicit
    /// square root notation when the exponent has denominator 2.
    /// </remarks>
    let rewriteAsPowerSqrt = function 
        | Power(x, Number n) when n.Denominator = 2I -> hold(sqrt x) ** Expression.FromInteger(n.Numerator)
        | x -> x

    /// <summary>
    /// Repeatedly applies a set of substitutions until no more substitutions can be made.
    /// </summary>
    /// <remarks>
    /// Iteratively replaces using the given substitution list (in swapped order) until none of the
    /// original target expressions remain in the result.
    /// </remarks>
    /// <param name="expr">The expression to transform.</param>
    /// <param name="substs">A list of (original, replacement) pairs.</param>
    /// <returns>The expression with all substitutions applied exhaustively.</returns>
    let substituteUntilDone (expr: Expression, substs: (Expression * Expression) list) : Expression =
        let rec substitute acc =
            let acc' = replace (List.map swap substs) acc
            if List.exists (fun (orig, _) -> containsVar orig acc') substs then
                substitute acc'
            else
                acc'
        substitute expr

    /// <summary>
    /// Determines whether an expression is a linear function.
    /// </summary>
    /// <remarks>
    /// Returns true for <see cref="IsDerivative"/>, <see cref="IsIntegral"/>,
    /// <see cref="Summation"/>, and <see cref="Sum"/> expressions — i.e. expression
    /// types that distribute over addition.
    /// </remarks>
    let isLinearFn = function 
        | IsDerivative _ -> true
        | IsIntegral _ -> true
        | Summation _ -> true
        | Sum _ -> true
        | _ -> false

module Trigonometric =
    /// <summary>
    /// Applies trigonometric simplification to an expression after a light simplification pass.
    /// </summary>
    /// <param name="e">Expression to simplify.</param>
    /// <returns>Expression with trigonometric identities applied.</returns>
    let fullsimplify (e:Expression) =
        e |> Expression.simplifyaux true false |> Trigonometric.simplify |> Trigonometry.simplifyWithTable
        
/// <summary>
/// Level of simplification to apply: Low (lightweight), Default (standard), Mid (full algebraic), High (full + trigonometric).
/// </summary>
type SimplificationLevel =
    | Low 
    | Default 
    | Mid 
    | High 
    
type Expression with
    /// <summary>
    /// Indexes into a symbol with an integer subscript (e.g., x.[0]).
    /// </summary>
    member x.Item
        with get (i:int) = sub x (ofInteger i)

    /// <summary>
    /// Indexes into a symbol with an expression subscript.
    /// </summary>
    member x.Item
        with get (i:Expression) = sub x i

    /// <summary>
    /// Indexes into a symbol with a pair of subscripts.
    /// </summary>
    member x.Item
        with get (i:Expression, j:Expression) = subs x [i;j]

    /// <summary>
    /// Indexes into a symbol with three subscripts.
    /// </summary>
    member x.Item
        with get (i:Expression, j:Expression, k:Expression) = subs x [i;j;k]

    /// <summary>
    /// Indexes into a symbol with a list of subscripts.
    /// </summary>
    member x.Item
        with get (indxs:Expression list) = subs x indxs

    /// <summary>
    /// Returns a subscripted copy of the expression.
    /// </summary>
    member x.sub(i) = sub x i

    /// <summary>
    /// Returns a copy subscripted with a list of indices.
    /// </summary>
    member x.sub(indices) = subs x indices 

    /// <summary>
    /// Determines whether the expression represents a NaN (not-a-number) floating-point value.
    /// </summary>
    member x.IsNaN = 
        match x with 
        | Approximation (Real r) -> Double.IsNaN r
        | _ -> false
    
    /// <summary>
    /// Simplifies the expression using the specified simplification level.
    /// </summary>
    /// <param name="simplificationLevel">Optional level: Low, Default, Mid, or High.</param>
    /// <returns>The simplified expression.</returns>
    member e.simplify(?simplificationLevel) =
        let simpllevel = defaultArg simplificationLevel SimplificationLevel.Default 
        match simpllevel with 
        | SimplificationLevel.Default -> Expression.simplify e
        | SimplificationLevel.Low -> Expression.simplifyLite e
        | SimplificationLevel.Mid -> Expression.fullSimplify e
        | SimplificationLevel.High -> Expression.fullerSimplify e

/// <summary>
/// Functions for rational expression manipulation: simplification, rounding, rationalization, and numerator/denominator operations.
/// </summary>
module Rational =
    open FSharp.Core.Operators
    open Prelude.Common

    /// <summary>
    /// Converts a finite numeric expression or interval to an English-language description,
    /// returning <c>None</c> for non-numeric or non-finite values.
    /// </summary>
    /// <param name="n">Rounding precision.</param>
    /// <param name="x">Expression to convert.</param>
    /// <returns>English string representation of the numeric value, or <c>None</c>.</returns>
    let tryToEnglish n x =
        let finiteFloat e =
            match Expression.toFloat e with
            | Some f when Double.IsFinite f -> Some f
            | _ -> None
        match x with
        | IntervalF i ->
            let struct(a, b) = i.Pair
            if Double.IsFinite a && Double.IsFinite b then
                Some $"{numberToEnglish n a} to {numberToEnglish n b}"
            else None
        | Interval(l, r) ->
            match finiteFloat l, finiteFloat r with
            | Some a, Some b -> Some $"{numberToEnglish n a} to {numberToEnglish n b}"
            | _ -> None
        | _ ->
            finiteFloat x |> Option.map (numberToEnglish n)

    /// <summary>
    /// Converts a numeric expression to an English-language description.
    /// </summary>
    /// <param name="n">Rounding precision.</param>
    /// <param name="x">Expression to convert.</param>
    /// <returns>English string representation of the numeric value.</returns>
    let toEnglish n x = tryToEnglish n x |> Option.defaultValue ""

    /// floor(log10 |f|) for a nonzero rational, counted from the digits of its numerator and
    /// denominator, so it is exact where a float logarithm overflows or loses the last place.
    let internal orderOfMagnitude (f : BigRational) =
        let digits (i : BigInteger) = (BigInteger.Abs i).ToString().Length
        let guess = digits f.Numerator - digits f.Denominator
        if BigRational.Abs f >= BigRational.Pow(10N, guess) then guess else guess - 1

    /// |f| / 10^magnitude as a float in [1, 10). The division happens on integers, so a numerator
    /// or denominator too large for a float does no harm.
    let internal mantissa (f : BigRational) magnitude =
        let m = BigRational.Abs f / BigRational.Pow(10N, magnitude)
        float (BigInteger.Divide(m.Numerator * BigInteger.Pow(10I, 17), m.Denominator)) / 1e17

    /// A rational as a float, safe for any numerator and denominator while the value itself fits.
    let internal rationalToFloat (f : BigRational) =
        let fits (i : BigInteger) = BigInteger.Abs i < BigInteger.Pow(10I, 300)
        if f.IsZero then 0.
        elif fits f.Numerator && fits f.Denominator then float f.Numerator / float f.Denominator
        else
            let magnitude = orderOfMagnitude f
            float f.Sign * mantissa f magnitude * 10. ** float magnitude

    /// mantissa * 10^n to the given significant digits when |f| is below 10^-3 or at least 10^4.
    let private scientific (digits : int) (f : BigRational) =
        if f.IsZero then None
        else
            let magnitude = orderOfMagnitude f
            if magnitude >= -3 && magnitude <= 3 then None
            else
                let m, magnitude =
                    match smartround digits (mantissa f magnitude) with
                    | m when m >= 10. -> m / 10., magnitude + 1 //9.996 to 3 digits is 10.0
                    | m -> m, magnitude
                let m = float f.Sign * m
                // The exponent hold keeps negative powers of ten out of the denominator.
                let pow10 = Power(10Q, seal (ofBigInteger (BigInteger magnitude)))
                Some (if m = 1. then pow10 else Product [ ofFloat m; pow10 ])

    let private simplifyFloat digits (r : float) =
        if Double.IsNaN r || Double.IsInfinity r then ofFloat r
        else
            match scientific digits (BigRational.fromFloat64 r) with
            | Some sci -> sci
            | None -> ofFloat (smartround digits r)

    let private simplifyAtoms digits = function
        | Approximation (Approximation.Real r) -> simplifyFloat digits r
        | IntervalF i ->
            let (l,r) = i.Pair.ToTuple()
            let a = simplifyFloat digits l
            let b = simplifyFloat digits r
            if a = b then a else Interval (a, b)
        | Number n as num -> defaultArg (scientific digits n) num
        | x -> x

    /// <summary>
    /// Puts the numbers of an expression into a readable form, to the given significant digits.
    /// A number below 10^-3 or at least 10^4 in size becomes mantissa * 10^n, floats are rounded,
    /// and exact rationals of ordinary size stay exact. Exponents are left alone.
    /// </summary>
    /// <param name="digits">Significant digits to keep.</param>
    /// <returns>Expression with numbers simplified.</returns>
    let rec simplifyNumbers (digits : int) =
        function
        | Interval(a,b) -> Interval(simplifyNumbers digits a, simplifyNumbers digits b)
        | Power(x, n) -> Power(simplifyNumbers digits x, n)
        | Sum l -> Sum(List.map (simplifyNumbers digits) l)
        | Product l ->
            List.map (simplifyNumbers digits) l
            |> List.reduce (*)
            |> simplifyAtoms digits
        | Function(f, x) -> Function(f, simplifyNumbers digits x)
        | FunctionN(f, l) -> FunctionN(f, List.map (simplifyNumbers digits) l)
        | x -> simplifyAtoms digits x

    /// Rounds every closed numeric part of an expression: numbers, constants and functions of
    /// them. Exact integers, exponents and anything holding a symbol are left alone. The numeric
    /// factors of a product, and the numeric terms of a sum, are combined before they are rounded,
    /// so 2*pi*x rounds 2*pi once.
    let rec internal roundParts (roundRational : BigRational -> Expression) (roundFloat : float -> Expression) e =
        let go = roundParts roundRational roundFloat
        match e with
        | Number n when n.IsInteger -> e
        | Number n -> roundRational n
        | _ ->
            match Expression.toFloat e with
            | Some v when Double.IsNaN v || Double.IsInfinity v -> e
            | Some v -> roundFloat v
            | None ->
                let children combine l =
                    let closed, rest = List.partition (Expression.toFloat >> Option.isSome) l
                    let rest = List.map go rest
                    match closed with
                    | [] -> rest
                    | _ -> go (combine closed) :: rest
                match e with
                | Sum l -> children List.sum l |> List.sum
                | Product l -> children (List.reduce (*)) l |> List.reduce (*)
                | Power(b, p) -> Power(go b, p)
                | Function(fn, x) -> Function(fn, go x)
                | FunctionN(fn, l) -> FunctionN(fn, List.map go l)
                | Interval(a, b) -> Interval(go a, go b)
                | Id(x, tag) -> Id(go x, tag)
                | x -> x

    /// <summary>
    /// Rationalizes the denominator of an expression by multiplying numerator and denominator by the denominator.
    /// </summary>
    /// <param name="x">Expression to rationalize.</param>
    /// <returns>Rationalized expression.</returns>
    let radicalRationalize x =
        let den = Rational.denominator x
        if den <> 1Q then
            let num = Rational.numerator x
            num * den / Algebraic.expand(Algebraic.expand((den * den)))
        else x

    /// <summary>
    /// Rationalizes the denominator using its conjugate (for denominators of the form a+b).
    /// </summary>
    /// <param name="x">Expression to rationalize.</param>
    /// <returns>Rationalized expression.</returns>
    let rationalizeWithConjugate x =
        match Rational.denominator x with
        | Sum[a;b] as den ->
            let num = Rational.numerator x
            let den' = Sum[a; -b]
            num*den'/Algebraic.expand(Algebraic.expand(den*den'))
        | _ -> x

    /// <summary>
    /// Rationalizes the numerator using its conjugate (for numerators of the form a+b).
    /// </summary>
    /// <param name="x">Expression to rationalize.</param>
    /// <returns>Rationalized expression.</returns>
    let rationalizeNumeratorWithConjugate x =
        match Rational.numerator x with
        | Sum[a;b] as num ->
            let den = Rational.denominator x
            let num' = Sum[a; -b]
            Algebraic.expand(Algebraic.expand(num*num'))/(den * num')
        | _ -> x

    ///Apply a function to the numerator of any rational whose denominator <> 1
    let applyToNumerator f x =
        let num = Rational.numerator x
        let den = Rational.denominator x
        if den <> 1Q then (f num) / (Expression.simplify den)
        else x

    ///given (a+b)/x, returns a/x + b/x
    let splitSumInNumerator x =
        let n = Rational.numerator x
        let d = Rational.denominator x

        if d <> 1Q then
            match n with
            | Sum l ->
                List.map (fun e -> e / d) l |> Sum
            | _ -> x
        else x

    ///given a rational with a sum in the numerator, partitions into numerators for which f is true vs false. Eg (a+b+c)/x, returns (a+b)/x+c/x if f = ((=) c) as it splits for c only.
    let partitionSumInNumerator f x =
        let n = Rational.numerator x
        let d = Rational.denominator x

        if d <> 1Q then
            match n with
            | Sum l ->
                let split, remainGrouped = List.partition f l
                Sum remainGrouped/d + Sum(List.map (fun e -> e / d) split)
            | _ -> x
        else x

    ///given (a*b)/(c*d) return a/c * b/d
    let splitQuotientOfProducts = function 
        | Divide(x,y) ->
            printfn "here"
            match x, y with
            | Product l1, Product l2 when List.length l1 = List.length l2 ->
                let qs = List.map2 (/) l1 l2
                printfn "%A" qs
                Product (List.map hold qs)

            | _ -> x/y
        | x -> x


    /// <summary>
    /// Applies a function to the denominator of a rational expression.
    /// </summary>
    /// <param name="f">Transformation function for the denominator.</param>
    /// <param name="x">Expression to transform.</param>
    /// <returns>Expression with denominator transformed.</returns>
    let applyToDenominator f x =
        let num = Rational.numerator x
        let den = Rational.denominator x
        num / (f den)

    /// <summary>
    /// Combines terms of a sum into a single rational when all denominators are equal.
    /// </summary>
    /// <returns>Consolidated rational expression, or the original if denominators differ.</returns>
    let consolidateNumerators = function
        | Sum l as f ->
            let denominators = Hashset(List.map Rational.denominator l)
            if denominators.Count = 1 then
               let d = Seq.head denominators
               let n = List.map Rational.numerator l |> Sum
               n / d
            else f
        | f -> f

    /// <summary>
    /// Groups terms of a sum by their denominators and combines each group into a single rational.
    /// </summary>
    /// <returns>Expression with terms grouped by common denominator.</returns>
    let groupSumsByDenominator = function
        | Sum l ->
            l |> List.groupBy Rational.denominator
              |> List.map (snd >> List.sum >> Rational.expand)
              |> Sum
        | f -> f

type Rational() =
    /// <summary>
    /// Rounds the numeric parts of an expression, evaluating constants and functions of numbers
    /// on the way: <c>Rational.round(x)</c> to the nearest integer, <c>Rational.round(x, 2)</c> to two
    /// decimal places, <c>Rational.round(x, sigDigits = 3)</c> to three significant digits, where
    /// very large and very small numbers come back as mantissa * 10^n. Midpoints round away from
    /// zero. Exact integers, exponents and symbols are left alone.
    /// </summary>
    static member round(x : Expression, ?places : int, ?sigDigits : int) =
        match places, sigDigits with
        | Some _, Some _ ->
            invalidArg "sigDigits" "Rational.round takes decimal places or significant digits, one of the two"
        | None, Some digits ->
            if digits < 1 then invalidArg "sigDigits" "Rational.round needs at least 1 significant digit"
            let roundRational (n : BigRational) =
                let magnitude = Rational.orderOfMagnitude n
                //outside this range simplifyNumbers writes the number as mantissa * 10^n, from the exact value
                if magnitude < -3 || magnitude > 3 then Number n
                else ofFloat (smartround digits (Rational.rationalToFloat n))
            Rational.roundParts roundRational (smartround digits >> ofFloat) x
            |> Rational.simplifyNumbers digits
        | _, None ->
            let places = defaultArg places 0
            if places < 0 || places > 15 then invalidArg "places" "Rational.round takes 0 to 15 decimal places"
            let scale = BigRational.Pow(10N, places)
            let roundRational (n : BigRational) =
                let shifted = BigRational.floor (BigRational.Abs n * scale + 1N / 2N) * System.Numerics.BigInteger n.Sign
                let exact = BigRational.FromBigInt shifted / scale
                if places = 0 then Number exact
                else
                    match Rational.rationalToFloat exact with
                    | v when System.Double.IsInfinity v -> Number exact
                    | v -> ofFloat v
            let roundFloat (v : float) =
                let rounded = System.Math.Round(v, places, System.MidpointRounding.AwayFromZero)
                if places = 0 && abs rounded < 1e15 then ofBigInteger (System.Numerics.BigInteger rounded)
                else ofFloat rounded
            Rational.roundParts roundRational roundFloat x

type Prob () =
    /// <summary>
    /// Creates a probability expression P(x).
    /// </summary>
    static member P(x) = FunctionN(Probability, [symbol "P"; x ])
    /// <summary>
    /// Creates a named probability expression with a custom label.
    /// </summary>
    static member P(s,x) = FunctionN(Probability, [symbol s; x ])
    /// <summary>
    /// Creates a probability expression with an optional custom name.
    /// </summary>
    static member P(x,?name) =
        FunctionN(Probability, [symbol (defaultArg name "P");  x ])
    /// <summary>
    /// Creates a conditional probability expression with optional name and semicolon parameter.
    /// </summary>
    static member P(x,conditional, ?name, ?semicolon) =
        match semicolon with
        | Some true ->
            FunctionN(Probability, [symbol (defaultArg name "P");  x; conditional; Parameter ";" ])
        | _ ->
            FunctionN(Probability, [symbol (defaultArg name "P");  x; conditional])


/// <summary>
/// Utilities for converting symbolic function expressions to F# functions and composing them.
/// </summary>
module Fn =
    ///Given a function expression with a body, returns an F# function. See also
    ///toFnMV <see cref="M:MathNet.Symbolics.Core.toFnMV"/>
    let toFn f =
        match f with
        | IsFunctionExpr (_, xvar, fx) -> fun x -> Expression.replaceWith (konst x) xvar fx
        | IsFunctionExpr (_, Tupled vars, fx) ->
            function
            | (Tupled xs) -> Expression.replace (List.zip vars xs) fx
            | _ -> failwith "Need tupled input. See also makefuncMV"
        | _ -> failwith "Not a function, use makefuncOfExpr instead"

    ///Given a function expression with a body and that also takes a tuple as input, returns an F# function with type: Expression list -> Expression.
    let toFnMV f =
        match f with
        | IsFunctionExpr (_, Tupled vars, fx) ->
            fun xs -> Expression.replace (List.zip vars xs) fx 
        | _ -> failwith "Not a multivariate function with Tuple input, use makefunc instead"

    ///Returns an F# function given a formula expression
    let fnOfExpr xvar f =
        fun x -> Expression.replaceWith x xvar f

    ///Returns an F# function of type Expression list -> Expression given a formula expression
    let fnOfExprMV vars f =
        fun xs -> Expression.replace (List.zip vars xs) f

    ///Given a function expression, creates a function and then applies parameter. Best for single use.
    let applyfn f x = toFn f x

    /// <summary>
    /// Composes two function expressions f and g, returning g ∘ f as a new function expression.
    /// Supports both single-variable and tupled multi-variable functions with arity checking.
    /// </summary>
    /// <param name="g">Outer function expression.</param>
    /// <param name="f">Inner function expression.</param>
    /// <returns>A new function expression representing g ∘ f.</returns>
    let composeSonnet g f = 
        match (f, g) with 
        | IsFunctionExpr(Identifier (Symbol fn), Tupled xs, Tupled fx), IsFunctionExpr(Identifier (Symbol gn), Tupled ys, Tupled gexpr) -> 
            if fx.Length <> ys.Length then
                failwithf "Function arity mismatch: %s returns %d values but %s takes %d parameters" 
                     fn fx.Length gn ys.Length
            // Compose by substituting f's outputs into g's inputs
            Fn.fxn (gn + " o " + fn) (Tupled xs) (Tupled (List.map (fun gx -> Expression.replace (List.zip ys fx) gx) gexpr))
                    
        | IsFunctionExpr(Identifier (Symbol fn), x, fx), IsFunctionExpr(Identifier (Symbol gn), y, gy) -> 
            // Simple case - substitute f's output into g's input
            Fn.fxn (gn + " o " + fn) x (Expression.replaceWith (konst fx) y gy)
                
        | _ -> failwith "Both arguments must be functions"

    //let composeGPT4o g f = 
    //    match (f, g) with 
    //    | IsFunctionExpr(fn, Tupled xs, fx), IsFunctionExpr(gn, Tupled ys, gexpr) -> 
    //        // Replace the variables in gexpr with the expressions from fx
    //        let composedExpr = Expression.replace (List.zip ys (List.map (fun x -> Expression.replace (List.zip xs [x]) fx) ys)) gexpr
    //        Fn.fxn (gn + " o " + fn) xs composedExpr
    //    | IsFunctionExpr(fn, x, fx), IsFunctionExpr(gn, y, gy) -> 
    //        Fn.fxn (gn + " o " + fn) x (Expression.replaceWith fx y gy)
    //    | _ -> failwith "Invalid function expressions for composition"

    //let composeO1mini g f = 
    //    match (f, g) with 
    //    // Handle composition where both functions take tuples as input
    //    | IsFunctionExpr(fn, Tupled xs, Tupled fx), IsFunctionExpr(gn, Tupled ys, Tupled gexpr) -> 
    //        if List.length ys <> List.length xs then
    //            failwith "Variable count mismatch in composition."
    //        else
    //            // Create a substitution list by zipping f's variables with g's expressions
    //            let substitution = List.zip xs gexpr
    //            // Replace f's variables in its body with g's expressions
    //            let composedBody = Expression.replace substitution (Tupled fx)
    //            // Create a new function representing the composition
    //            Fn.fxn (gn + " ∘ " + fn) ys composedBody

        // Handle composition where both functions take single expressions as input
        | IsFunctionExpr(fn, x, fx), IsFunctionExpr(gn, y, gy) -> 
            Fn.fxn (gn + " ∘ " + fn) x (Expression.replaceWith (konst fx) y gy)
   
    /// <summary>
    /// Composes two function expressions, handling single and tupled parameter cases, with automatic matching of output count to input arity.
    /// </summary>
    /// <param name="g">Outer function expression.</param>
    /// <param name="f">Inner function expression.</param>
    /// <returns>A new function expression representing g ∘ f.</returns>
    let composeO1 g f =
        match (f, g) with 
        | IsFunctionExpr(Identifier (Symbol fnNameF), paramsF, bodyF), IsFunctionExpr(Identifier (Symbol fnNameG), paramsG, bodyG) ->
            let substitution =
                match paramsG, bodyF with
                | Tupled ys, Tupled fs when List.length ys = List.length fs ->
                    List.zip ys fs
                | Tupled ys, _ when List.length ys = 1 ->
                    [ (ys.Head, bodyF) ]
                | _, _ ->
                    [ (paramsG, bodyF) ]
            let composedBody = Expression.replace substitution bodyG
            Fn.fxn (fnNameG + " o " + fnNameF) paramsF composedBody
        | _ -> failwith "Cannot compose the provided functions"

    //let compose g f = 
    //    match (f, g) with 
    //    | IsFunctionExpr(fn, Tupled xs, Tupled fx), IsFunctionExpr(gn, Tupled ys, Tupled gexpr) ->  
            
    //    | IsFunctionExpr(fn, x, fx), IsFunctionExpr(gn, y, gy) -> 
    //        Fn.fxn (gn + " o " + fn) x (Expression.replaceWith fx y gy)      
     
module Ops =
    /// <summary>
    /// Returns the maximum of two expressions, evaluating numbers when possible.
    /// </summary>
    let max2 a b =
        match (a,b) with
            | PositiveInfinity, _ -> a
            | _, PositiveInfinity -> b
            | a , b when a = b -> a
            | Number n, Number m -> Expression.FromRational (max n m)
            | _ -> FunctionN(Function.Max, [a;b])
    /// <summary>
    /// Returns the minimum of two expressions, evaluating numbers when possible.
    /// </summary>
    let min2 a b =
        match (a,b) with
        | PositiveInfinity, _ -> b
        | _, PositiveInfinity -> a
        | a , b when a = b -> a
        | Number n, Number m -> Expression.FromRational (min n m)
        | _ -> FunctionN(Function.Min, [a;b])

type Ops () =
    /// <summary>Returns the maximum of an expression wrapped in a Max function.</summary>
    static member max(x) = Function(Max, x)
    /// <summary>Returns the minimum of an expression wrapped in a Min function.</summary>
    static member min(x) = Function(Min, x)
    /// <summary>Returns the maximum of two expressions.</summary>
    static member max(a,b) = Ops.max2 a b
    /// <summary>Returns the minimum of two expressions.</summary>
    static member min(a,b) = Ops.min2 a b
    /// <summary>Returns the maximum of a list of expressions.</summary>
    static member max(xs) = FunctionN(Max, xs)
    /// <summary>Returns the minimum of a list of expressions.</summary>
    static member min(xs) = FunctionN(Min, xs)


/// <summary>
/// Module containing functions for symbol indexing on provided expressions and variables.
/// The module includes several functions such as `createSymbolLookUp`, `eraseIndexing`, 
/// `applySymbolLookUp`, and `createLookUp` that work together to replace indexed variables with 
/// a given replacement, create look up tables with each index assigned to a corresponding index 
/// in a table, apply symbol lookup to an expression, and create a symbol lookup for the given 
/// values starting from the given start index respectively.
/// </summary>
module Indices =
    /// <summary>
    /// Given variables such as c_1, c_2, c_3, replaces them with the specified replacement.
    /// </summary>
    /// <param name="startIndex">Start index for variable range.</param>
    /// <param name="stopIndex">End index for variable range.</param>
    /// <param name="replacement">Expression to substitute for indexed variables.</param>
    /// <param name="var">Base variable expression.</param>
    /// <returns>List of (indexed variable, replacement) pairs.</returns>
    let eraseIndexing startIndex stopIndex replacement (var:Expression) =
        [for k in startIndex..stopIndex do var.[k], replacement]

    /// <summary>
    /// Given a symbol name, creates a lookup table with each indexed variable assigned to a corresponding value.
    /// </summary>
    /// <param name="startIndex">Start index for the variable range.</param>
    /// <param name="vals">Sequence of values to assign.</param>
    /// <param name="var">Base variable name.</param>
    /// <returns>List of (variable name, value) pairs.</returns>
    let createLookUp startIndex (vals:Expression seq) (var:string) =
        let vs = Seq.toArray vals
        [for k in 0..vs.Length - 1 -> var + "_" + string (k+startIndex), vs.[k]]

    /// <summary>
    /// Creates a symbol lookup for the given values starting from the given startIndex.
    /// </summary>
    /// <param name="startIndex">The start index for the variables.</param>
    /// <param name="vals">An enumerable collection of expressions.</param>
    /// <param name="var">The variable for which symbol lookup needs to be created.</param>
    let createSymbolLookUp startIndex (vals:Expression seq) (var:Expression) =
        let vs = Seq.toArray vals
        [for k in 0..vs.Length - 1 -> var.[(k+startIndex)], vs.[k]]
        
    /// <summary>
    /// Creates a function that given an expression, replaces the indexed variables with the given values.
    /// </summary>
    /// <param name="startIndex">The starting index for the symbol lookup.</param>
    /// <param name="vals">A sequence of values.</param>
    /// <param name="var">A variable expression.</param>
    /// <returns>A function that given an expression, replaces the indexed variables with the given values.</returns>
    let applySymbolLookUp startIndex (vals:Expression seq) (var:Expression) = 
        let vs = Seq.toArray vals
        [for k in 0..vs.Length - 1 -> var.[(k+startIndex)], vs.[k]]
        |> Expression.replace
         
/// <summary>
/// Generates fresh variable names of the form prefix_index (e.g., x_1, x_2, x_3).
/// </summary>
/// <remarks>
/// The optional <c>letter</c> parameter sets the variable name prefix (default "x").
/// The optional <c>startindex</c> parameter sets the starting counter value (default 0).
/// </remarks>
type FreshVar(?letter, ?startindex) =
    let letter = defaultArg letter "x"
    let startindex = defaultArg startindex 0
    let mutable i = startindex
    /// <summary>Generates the next fresh variable name and advances the counter.</summary>
    /// <returns>A new symbol expression with an incremented index.</returns>
    /// <example>
    /// <code>
    /// let fv = FreshVar("y", 0)
    /// fv.next()  // => symbol "y_1"
    /// fv.next()  // => symbol "y_2"
    /// </code>
    /// </example>
    member this.next () =
        i <- i + 1
        !(sprintf $"{letter}_{i}")

    /// <summary>Resets the variable counter back to the start index.</summary>
    member this.Reset () = i <- 0
    /// <summary>Gets the current counter value.</summary>
    member this.Current = i
