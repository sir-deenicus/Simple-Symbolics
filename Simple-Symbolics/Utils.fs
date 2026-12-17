/// <summary>
///  Core Util functions.
/// </summary>
///
/// <namespacedoc>
///   <summary>Extension to MathNet.Symbolics which allows for flexible descriptions of and computations on symbolic math expressions.</summary>
///
///   <remarks>Simple Symbolics is a library built atop MathNet Symbolics. It is not meant to be a replacement for computer algebra systems. Such systems are largely automatic and quite heavyweight. This project intends to diverge a bit from typical CAS to look at what happens when you simply automate tedium and slightly augment a human? The manipulations are meant as much as possible to mirror what a human would do. The code can thus serve as a description of how humans typically approach these problems. Otherwise, it also provide tools that can be combined to do so. An example is indefinite integration. CAS systems can in instances give very unintuitive answers or otherwise fail to complete where a human could. Another difference is the intention to combine with basic logic programming and serve as a note taking tool when reading mathematical papers. This system will then augment the working memory for the reader but also (end goal) allow manipulation of some of the claims.</remarks>
/// </namespacedoc>
module MathNet.Symbolics.Utils

open MathNet.Symbolics
open System
open Microsoft.FSharp
open Prelude.Math
open Prelude.Common
open MathNet.Numerics

/// <summary>
/// Represents a traced explanation of operations on a value, either as a string, an operation, or an instruction with a description.
/// </summary>
type TraceExplain<'a> =
     | Str of string
     | Op of ('a -> 'a)
     | Instr of ('a -> 'a) * string

/// <summary>
/// Additional list utility functions including filterMap, product, removeDuplicates, and ofExpressionSum.
/// </summary>
module List =
    let filterMap filter map xs =
        [ for x in xs do
            if filter x then yield map x ]

    let product xs ys =
        [ for x in xs do
            for y in ys do
                yield x, y ]

    let removeDuplicates (xs:_ list) = List.ofSeq (Hashset(xs))

    let ofExpressionSum = function
        | Sum l -> l
        | x -> [x]

/// <summary>
/// Hashset utility extending with a union function that mutates and returns the first set.
/// </summary>
module Hashset =
    let union (h1:Hashset<_>) h2 = h1.UnionWith(h2); h1

/// <summary>
/// Option utility with mapOrAdd for optional default values.
/// </summary>
module Option =
    let mapOrAdd def f =
        function
        | None -> Some def
        | Some y -> Some(f y)

/// <summary>
/// Common mathematical constants: pi, e, and the imaginary unit i.
/// </summary>
module Constants =
    open Operators
    let π = pi
    let pi = pi
    let e = Constant Constant.E
    let i = Constant Constant.I

let ⅈ = Constants.i
let ⅇ = Constants.e
let π = pi

/// <summary>Safely evaluates a function, returning the input unchanged on exception.</summary>
let safeEval f x = try f x with _ -> x
/// <summary>Flips the argument order of a two-argument function.</summary>
let flip f a b = f b a
/// <summary>Swaps the elements of a tuple.</summary>
let swap (a,b) = (b,a)
/// <summary>Returns the first element of a triple.</summary>
let fst3 (a, _, _) = a
/// <summary>Applies a function to both elements of a pair.</summary>
let pairmap f (x, y) = f x, f y
/// <summary>Returns the maximum of two values.</summary>
let max2 (a,b) = max a b
/// <summary>Ignores the second argument and returns the first function.</summary>
let ignoreFirst f _ = f
/// <summary>Returns "-" for negative numbers, "" otherwise.</summary>
let signstr x = if x < 0. then "-" else ""


/// <summary>Merges two lists of lists by concatenating corresponding inner lists.</summary>
let mergeTwoListOfLists (l1:List<List<_>>) (l2:List<List<_>>) = List.map2 (fun a b -> a @ b) l1 l2

/// <summary>Merges two arrays of arrays by concatenating corresponding inner arrays.</summary>
let mergeTwoArrayOfArrays (l1:_[][]) (l2:_[][]) = Array.map2 (fun a b -> Array.append a b) l1 l2

/// <summary>Logical exclusive-or operation.</summary>
let xor a b = (a && not b) || (not a && b)

/// <summary>Computes successive differences between adjacent elements in a sequence.</summary>
let inline pairwiseDiff sequence = sequence |> Seq.pairwise |> Seq.map (fun (a,b) -> b - a)


let [<Literal>] InfixFormat = "Infix"
let [<Literal>] LatexFormat = "Latex"

let internal expressionFormatterFor isLatex = if isLatex then LaTeX.format else Infix.format
let internal spaceFor isLatex = if isLatex then " \\; " else " "

let mutable expressionFormater = expressionFormatterFor false
let mutable expressionFormat = InfixFormat

/// <summary>Returns spacing appropriate for the current expression format (infix vs LaTeX).</summary>
let space() = spaceFor (expressionFormat <> InfixFormat)
/// <summary>Returns a newline appropriate for the current expression format.</summary>
let newline() = if expressionFormat = InfixFormat then "\n" else "\n \\\\ "
/// <summary>Returns a not-equal symbol appropriate for the current format.</summary>
let notequalStr() = if expressionFormat = InfixFormat then "<>" else " \\neq; "

/// <summary>Wraps brackets for the current expression format (infix vs LaTeX \left/\right).</summary>
let leftBrackets si s = if expressionFormat = InfixFormat then si else "\\left" + s
/// <summary>Wraps brackets for the current expression format (infix vs LaTeX \left/\right).</summary>
let rightBrackets si s = if expressionFormat = InfixFormat then si else "\\right" + s

/// <summary>Returns a left brace for the current format.</summary>
let leftBrace () = leftBrackets "{" "\\{"
/// <summary>Returns a right brace for the current format.</summary>
let rightBrace () = rightBrackets "}" "\\}"

/// <summary>Returns a left bracket for the current format.</summary>
let leftBracket () = leftBrackets "[" "\\["
/// <summary>Returns a right bracket for the current format.</summary>
let rightBracket () = rightBrackets "]" "\\]"

/// <summary>Formats an expression using the current global expression formatter.</summary>
let fmt e = expressionFormater e

/// <summary>Creates a symbol expression from a string (alias for Operators.symbol).</summary>
let symbol = Operators.symbol

/// <summary>Switches the global expression format to Infix notation.</summary>
let setInfix() =
    expressionFormat <- InfixFormat
    expressionFormater <- expressionFormatterFor false

/// <summary>Switches the global expression format to LaTeX notation.</summary>
let setLatex() =
    expressionFormat <- LatexFormat
    expressionFormater <- expressionFormatterFor true

//========================

/// <summary>Inline alias for abs.</summary>
let inline absf x = Core.Operators.abs x
/// <summary>Inline alias for log.</summary>
let inline logf x = Core.Operators.log x
/// <summary>Inline alias for exp.</summary>
let inline expf x = Core.Operators.exp x
/// <summary>Inline alias for log10.</summary>
let inline log10f x = Core.Operators.log10 x
/// <summary>Inline alias for sqrt.</summary>
let inline sqrtf x = Core.Operators.sqrt x
/// <summary>Inline alias for sin.</summary>
let inline sinf x = Core.Operators.sin x
/// <summary>Inline alias for cos.</summary>
let inline cosf x = Core.Operators.cos x
/// <summary>Inline alias for tan.</summary>
let inline tanf x = Core.Operators.tan x
/// <summary>Inline alias for acos.</summary>
let inline acosf x = Core.Operators.acos x
/// <summary>Inline alias for ceil.</summary>
let inline ceilf x = FSharp.Core.Operators.ceil x
/// <summary>Inline alias for floor.</summary>
let inline floorf x = FSharp.Core.Operators.floor x

/// <summary>
/// Rounds a float to n significant digits, keeping every digit left of the decimal point:
/// 0.012345 to 3 digits is 0.0123, 1.2345 is 1.23 and 123456.789 is 123457.
/// Returns the rounded value with the number of decimal places that shows those digits.
/// Midpoints round away from zero. Zero, NaN and the infinities pass through.
/// </summary>
let smartroundEx n x =
    if x = 0. || Double.IsNaN x || Double.IsInfinity x then x, 0
    else
        let places (v : float) = n - 1 - int (floorf (log10f (absf v))) |> max 0
        let p = places x
        if p > 15 then x, p
        else
            let rounded = Math.Round(x, p, MidpointRounding.AwayFromZero)
            //0.99996 to 3 digits rounds up to 1, which needs 2 places where 0.99996 needed 3
            rounded, (if rounded = 0. then p else places rounded)

/// <summary>Rounds a float to n significant digits, keeping every digit left of the decimal point.</summary>
let smartround n = smartroundEx n >> fst


//========================
/// <summary>Creates an expression from a BigRational.</summary>
let ofRational r = Expression.FromRational r
/// <summary>Creates an expression from an int.</summary>
let ofInteger i = Expression.FromInt32 i
/// <summary>Creates an expression from a BigInteger.</summary>
let ofBigInteger i = Expression.FromInteger i
/// <summary>Creates an expression from a decimal.</summary>
let inline ofDecimal d = ofRational (BigRational.FromDecimal (decimal d))
/// <summary>Creates an Approximation expression from a float.</summary>
let ofFloat x = Approximation (Real x)

/// <summary>Converts a Number expression to a float Approximation.</summary>
let numToDecimal = function | Number n -> ofFloat(float n) | f -> f
/// <summary>Converts a Number expression to a rounded float Approximation.</summary>
let numToDecimalr roundto = function | Number n -> ofFloat(float n |> Prelude.Common.round roundto) | f -> f
/// <summary>Creates an IntervalF expression from two float bounds.</summary>
let intervalF a b = IntervalF (IntSharp.Types.Interval.FromInfSup(a,b))
/// <summary>Creates a raw interval from two float bounds.</summary>
let intervalFloat(a,b) = IntSharp.Types.Interval.FromInfSup(a,b)
/// <summary>Creates an Interval expression from two expression bounds.</summary>
let interval a b = Interval (a,b)

/// <summary>Converts degrees to radians as a symbolic expression.</summary>
let degreeToRadians deg = 1/180Q * Operators.pi * deg
/// <summary>Converts radians to degrees as a symbolic expression.</summary>
let radiansToDegree rad = (180Q * rad)/Operators.pi
 
//========================

/// <summary>Determines whether a function type only affects the first term of its arguments (e.g., Derivative, Gradient, Integral).</summary>
let functionFirstTermOnly = function
    | Gradient
    | Derivative
    | PartialDerivative
    | SumOver
    | ProductOver
    | Integral
    | Expectation -> true
    | _ -> false

/// <summary>
/// Represents a function type that can wrap an expression: identity, power, or a named Function.
/// </summary>
[<RequireQualifiedAccess>]
type FuncType =
     | Identity
     | Power of Expression
     | Function of Function
     member t.WrapExpression e =
        match t with
        | Power n -> Expression.Power(e, n)
        | Function f -> Expression.Function(f, e)
        | Identity -> e
     override t.ToString() =
        match t with
        | Power n -> " _ ^" + (expressionFormater n)
        | Function f -> string f
        | Identity -> "id"

[<RequireQualifiedAccess>]
module Fn =
    /// <summary>Creates a function symbol with the given name and parameter: <c>fn "g" y = g(y)</c>.</summary>
    let fn name x = FunctionN(Function.Func, [Operators.symbol name;x])
    /// <summary>Creates a function symbol with default name "f": <c>fx y = f(y)</c>.</summary>
    let fx x = FunctionN(Function.Func, [Operators.symbol "f";x])
    /// <summary>Creates a function with parameter, body, and default name "f": <c>fx2 x (x^2) = x |-> x^2</c>.</summary>
    let fx2 x expr = FunctionN(Function.Func, [Operators.symbol "f";x; expr])
    /// <summary>Creates a function with parameter, body, and given name: <c>fxn "g" x (x^2) = x |-> x^2</c>.</summary>
    let fxn name x expr = FunctionN(Function.Func, [Operators.symbol name;x; expr])

 
/// <summary>
/// Static factory for creating function expression nodes (Func type) with various signatures: named/unamed, single/multi-variable, with/without body.
/// </summary>
type Fn() =
    /// <summary>Creates a function symbol with name and parameter: <c>fx("g", y) = g(y)</c>.</summary>
    static member fx(name, x) = FunctionN(Function.Func, [Operators.symbol name;x])
    /// <summary>Creates a multi-variable function with default name "f" and tupled parameters.</summary>
    static member fx(xs: Expression list, expr) = 
        FunctionN(Function.Func, [Operators.symbol "f"; Tupled xs; expr]) 
    /// <summary>Creates a named multi-variable function with tupled parameters.</summary>
    static member fx(name, xs:Expression list, expr:Expression) = 
        FunctionN(Function.Func, [Operators.symbol name; Tupled xs; expr]) 
    /// <summary>Creates a function symbol with default name "f": <c>fx y = f(y)</c>.</summary>
    static member fx x = FunctionN(Function.Func, [Operators.symbol "f";x])
    /// <summary>Creates a function with parameter, body, and default name "f": <c>fx(x, x^2) = x |-> x^2</c>.</summary>
    static member fx(x, expr) = FunctionN(Function.Func, [Operators.symbol "f";x; expr])
    /// <summary>Creates a function with parameter, body, and given name: <c>fx("g", x, x^2) = x |-> x^2</c>.</summary>
    static member fx(name, x, expr) = FunctionN(Function.Func, [Operators.symbol name;x; expr])

/// <summary>Creates an unparameterized gradient expression.</summary>
let grad0 x = FunctionN(Gradient, [x])

/// <summary>Creates a gradient expression with respect to a variable.</summary>
let grad var x = FunctionN(Gradient, [x;var] )

///wrap input expression in Leibniz notation for differentiation.
let diff dx x = FunctionN(Derivative, [x;dx])

///wrap input expression in Leibniz notation for differentiation with respect to the nth variable
let diffnth n dx x = FunctionN(Derivative, [x;dx;n])

///use partial differentiation Leibniz notation
let pdiff dx x = FunctionN(PartialDerivative, [x;dx])

///a partial derivative with respect to the nth variable
let pdiffnth n dx x = FunctionN(PartialDerivative, [x;dx;n])

/// <summary>Creates a gamma function expression.</summary>
let gamma x = Function(Gamma,x)

/// <summary>Creates a digamma function expression.</summary>
let digamma x = Function(DiGamma, x)

/// <summary>Creates a beta function expression B(a,b).</summary>
let beta a b = FunctionN(Beta, [a;b])

/// <summary>Creates an incomplete beta function expression.</summary>
let incompleteBeta a b x = FunctionN(InCompleteBeta, [a;b; x])

/// <summary>Creates a regularized beta function expression.</summary>
let regularizedBeta a b x = FunctionN(RegularizedBeta, [a;b; x])

/// <summary>Creates log(gamma(x)).</summary>
let gammaln x = Function(Ln, (gamma x))

/// <summary>Creates gamma(x+1), the factorial via Gamma.</summary>
let facGamma x = gamma (x+1Q)
/// <summary>Creates log(gamma(x+1)), the log-factorial via Gamma.</summary>
let facln x = gammaln (x+1Q)
/// <summary>Creates a factorial expression.</summary>
let fac x = Function(Fac, x)
/// <summary>Creates a binomial coefficient expression C(n,k).</summary>
let choose n k = FunctionN(Choose, [n;k])
/// <summary>Creates a binomial coefficient expression (alias for choose).</summary>
let binomial n k = FunctionN(Choose, [n;k])
/// <summary>Creates a probability expression P(x).</summary>
let prob x = FunctionN(Probability, [symbol "P"; x ])
/// <summary>Creates a named probability expression P_n(x).</summary>
let probn n x = FunctionN(Probability, [symbol n; x ])
/// <summary>Creates a conditional probability expression P(x|theta).</summary>
let probc x theta = FunctionN(Probability, [ symbol "P"; x; theta ])
/// <summary>Creates a named conditional probability expression P_n(x|theta).</summary>
let probcn n x theta = FunctionN(Probability, [ symbol n; x; theta ])
/// <summary>Creates a parameterized probability expression P(x; theta).</summary>
let probparam x theta = FunctionN(Probability, [symbol "P";  x; theta; Parameter ";" ])
/// <summary>Creates a named parameterized probability expression P_s(x; theta).</summary>
let probparamn s x theta = FunctionN(Probability, [symbol s;  x; theta; Parameter ";" ])

/// <summary>Creates an error function expression erf(x).</summary>
let erf x = Function(Erf, x)

/// <summary>Creates an inverse error function expression erfinv(x).</summary>
let inverf x = Function(ErfInv, x)

/// <summary>Creates an expectation expression E[x] under distribution distr.</summary>
let expectation distr x = FunctionN(Function.Expectation, [ x; distr ])

/// <summary>Creates a summation expression from var=start to stop of fx.</summary>
let summation var start stop fx = FunctionN(SumOver, [fx;var;start;stop])

/// <summary>Creates a product expression from var=start to stop of fx.</summary>
let products var start stop fx = FunctionN(ProductOver, [fx;var;start;stop])

/// <summary>Sigma symbol alias for summation.</summary>
let Σ var start stop fx = summation var start stop fx

/// <summary>Pi symbol alias for products.</summary>
let Π var start stop fx = products var start stop fx

/// <summary>Creates a limit expression: limit of x as var approaches lim.</summary>
let limit var lim x = FunctionN(Limit, [var;lim;x])

/// <summary>Wraps an expression as a matrix type.</summary>
let matrix x = Generic(x,GenericExpressionType.Matrix)

/// <summary>Wraps an expression as a vector type.</summary>
let vec x = Generic(x,GenericExpressionType.Vector)

/// <summary>Creates a transpose expression.</summary>
let transpose x = Function(Transpose, x)

/// <summary>Creates an inverse expression.</summary>
let inverse x = Function(Inverse, x)

/// <summary>Creates a superscripted expression x^superscript.</summary>
let super x superscript = FunctionN(SupIndexed, [x;superscript])

/// <summary>Creates a subscripted expression x_subscript.</summary>
let sub x subscript = FunctionN(Indexed, [x; subscript])

/// <summary>Creates a multiply-subscripted expression.</summary>
let subs x subscripts = FunctionN(Indexed, x::subscripts)

/// <summary>Wraps a list of expressions into a Tupled expression.</summary>
let tuple x = Tupled(x)

/// <summary>Creates the KL-divergence notation D_KL(p || q).</summary>
let klDivergence px qx = FunctionN(Function.Func, [symbol @"D_{KL}"; tuple [px; qx]])

/// <summary>Creates a symbolic comparison predicate expression.</summary>
let private comparisonPredicate comparison left right = Operators.applyN comparison [left; right]

/// <summary>Creates a symbolic less-than predicate expression.</summary>
let (<.) (left: Expression) (right: Expression) = comparisonPredicate LessThan left right

/// <summary>Creates a symbolic less-than-or-equal predicate expression.</summary>
let (<=.) (left: Expression) (right: Expression) = comparisonPredicate LessThanOrEqual left right

/// <summary>Creates a symbolic greater-than predicate expression.</summary>
let (>.) (left: Expression) (right: Expression) = comparisonPredicate GreaterThan left right

/// <summary>Creates a symbolic greater-than-or-equal predicate expression.</summary>
let (>=.) (left: Expression) (right: Expression) = comparisonPredicate GreaterThanOrEqual left right

/// <summary>Creates a symbolic equality predicate expression.</summary>
let (==.) (left: Expression) (right: Expression) = comparisonPredicate Equal left right

/// <summary>Creates a symbolic inequality predicate expression.</summary>
let (<>.) (left: Expression) (right: Expression) = comparisonPredicate NotEqual left right

/// <summary>Combines symbolic predicate expressions with logical and.</summary>
let all conditions = Operators.applyN And conditions

/// <summary>Combines symbolic predicate expressions with logical or.</summary>
let any conditions = Operators.applyN Or conditions

/// <summary>Negates a symbolic predicate expression.</summary>
let notc condition = Operators.applyN Not [condition]

/// <summary>Represents one branch in a piecewise expression builder.</summary>
type PiecewiseCase =
    private
    | ConditionalPiecewiseCase of value: Expression * condition: Expression
    | OtherwisePiecewiseCase of Expression

/// <summary>Creates a conditional branch for the piecewise DSL.</summary>
let when_ condition value = ConditionalPiecewiseCase(value, condition)

/// <summary>Creates the unconditional default branch for the piecewise DSL.</summary>
let otherwise value = OtherwisePiecewiseCase value

/// <summary>Creates a piecewise expression from conditional branches and a default value.</summary>
let piecewise defaultValue conditionalCases =
    let branch =
        function
        | ConditionalPiecewiseCase(value, condition) -> Tupled [value; condition]
        | OtherwisePiecewiseCase _ ->
            invalidArg
                "conditionalCases"
                "Use cases [...] when including an otherwise branch, or pass only when_ branches to piecewise."

    conditionalCases
    |> List.map branch
    |> fun branches -> Operators.applyN Piecewise (branches @ [defaultValue])

/// <summary>Creates a piecewise expression from conditional branches followed by an otherwise branch.</summary>
let cases piecewiseCases =
    let rec loop acc =
        function
        | [] -> invalidArg "piecewiseCases" "A piecewise case list must end with otherwise."
        | OtherwisePiecewiseCase defaultValue :: [] ->
            acc |> List.rev |> piecewise defaultValue
        | OtherwisePiecewiseCase _ :: _ ->
            invalidArg "piecewiseCases" "The otherwise branch must be the final piecewise case."
        | (ConditionalPiecewiseCase _ as branch) :: rest ->
            loop (branch :: acc) rest

    loop [] piecewiseCases

/// <summary>Recognizes canonical piecewise expressions as ordered conditional branches and a default value.</summary>
let (|IsPiecewise|_|) =
    function
    | FunctionN(Piecewise, branches) ->
        let rec loop acc =
            function
            | [defaultValue] -> Some(List.rev acc, defaultValue)
            | Tupled [value; condition] :: rest -> loop ((value, condition) :: acc) rest
            | _ -> None

        loop [] branches
    | _ -> None

/// <summary>Operator alias for super (superscript).</summary>
let (^) a b = super a b

/// <summary>Creates a Definition expression.</summary>
let define a b = Definition(a,b, "")


///Define with left, right and description
let defineStr def = Definition def

/// <summary>Extracts the body of a Definition expression, returning the original if not a Definition.</summary>
let extractDefinition = function Definition(_,b, _) -> b | x -> x

/// <summary>Creates an indefinite integral expression.</summary>
let integral dx x = FunctionN(Integral, [ x; dx ])

/// <summary>Creates a definite integral expression from a to b.</summary>
let defintegral dx a b x = FunctionN(Integral, [ x; dx; a; b ])

/// <summary>Holds/seals an expression to prevent simplification.</summary>
let hold x = Id (x,"")

/// <summary>Holds/seals an expression with a tag string.</summary>
let taghold s x = Id(x,s)

/// <summary>Alias for hold.</summary>
let cage x = hold x

/// <summary>Alias for hold.</summary>
let seal x = hold x

/// <summary>Creates a ceiling function expression.</summary>
let ceil x = Function(Ceil, x)

/// <summary>Creates a floor function expression.</summary>
let floor x = Function(Floor,x)

///isolate "extracts" exprToIsolate from expr by dividing expr by exprToIsolate
///applying hold to that result and multiplying the result by exprToIsolate
///This is useful for keeping vector type variables from mixing with exressions
let isolate (exprToIsolate) expr =
    hold(expr/exprToIsolate) * exprToIsolate

///isolate "extracts" exprToIsolate from expr by dividing expr by exprToIsolate
///applying hold to that result and multiplying the result by exprToIsolate
///This is useful for keeping vector type variables from mixing with exressions
///This version adds a tag to the sealed variable. Tagged variables aren't simplified by default and require fullsimplify to be removed. They can allow more precise editing of expressions.
let isolateTagged (exprToIsolate) tag expr =
    taghold tag (expr/exprToIsolate) * exprToIsolate

///holdAndIsolate is a common pattern where we eg multiply by a quantity we want to keep isolated.
///it take a binary function f, (such as multiplication) and apply it as f a (hold b) |> isolate (hold b)
let holdAndIsolate f a b = f a (hold b) |> isolate (hold b)

///holdAndIsolate is a common pattern where we eg multiply by a quantity we want to keep isolated.
///it take a binary function f, (such as multiplication) and apply it as f a (hold b) |> isolate (hold b)
///This version adds a tag to the sealed variable. Tagged variables aren't simplified by default and require fullsimplify to be removed. They can allow more precise editing of expressions.
let holdAndIsolateTagged f tag a b = f a (taghold tag b) |> isolate (taghold tag b)

///this is just a function that holds a and b and multiplies them. hold keeps them from being simplified 
let dot a b = hold a * (repeat 2 hold b) //repeat 2 for the case a = b

/// <summary>
/// Utilities for manipulating held (sealed) expressions, including extracting leading negatives and removing holds.
/// </summary>
module Hold =
    /// <summary>
    /// Extracts a leading negative factor from a sealed product, factoring out -1.
    /// </summary>
    let extractLeadingNegative = function
        | Id(Product (Number n::_) as p, _) when n < 0N -> -1 * hold (p / -1)
        | x -> x

    /// <summary>
    /// Removes the hold (seal) from an expression, returning the inner expression directly.
    /// </summary>
    let remove = function
        | Id (x, _) -> x
        | x -> x
  
module Tuples =
    /// <summary>
    /// Computes the Cartesian product of two expressions, handling both tupled and non-tupled inputs.
    /// </summary>
    /// <param name="a">First expression (can be a tuple or single value)</param>
    /// <param name="b">Second expression (can be a tuple or single value)</param>
    /// <returns>A tupled expression containing all possible pairs from inputs</returns>
    /// <remarks>
    /// Handles four cases:
    /// 1. (a₁,a₂) × (b₁,b₂) → ((a₁,b₁),(a₁,b₂),(a₂,b₁),(a₂,b₂))
    /// 2. (a₁,a₂) × b → ((a₁,b),(a₂,b))
    /// 3. a × (b₁,b₂) → ((a,b₁),(a,b₂))
    /// 4. a × b → (a,b)
    /// 
    /// Examples:
    /// - cartesianProduct (tuple [x;y]) (tuple [1;2]) = tuple [(x,1);(x,2);(y,1);(y,2)]
    /// - cartesianProduct (tuple [x;y]) z = tuple [(x,z);(y,z)]
    /// - cartesianProduct x (tuple [1;2]) = tuple [(x,1);(x,2)]
    /// - cartesianProduct x y = tuple [x;y]
    /// </remarks> 
    let cartesianProduct (a:Expression) (b:Expression) = 
        let inline product l1 l2 = 
            List.product l1 l2
            |> List.map (fun (a,b) -> tuple [a;b])
            |> tuple
        match a, b with
        | Tupled l1, Tupled l2 -> product l1 l2
        | Tupled l1, b -> product l1 [b]
        | a, Tupled l2 -> product [a] l2
        | _ -> tuple [a;b]
                
    /// <summary>
    /// Combines two expressions into a single tupled expression, handling both tupled and non-tupled inputs.
    /// </summary>
    /// <param name="a">First expression (can be a tuple or single value)</param>
    /// <param name="b">Second expression (can be a tuple or single value)</param>
    /// <returns>A tupled expression containing all elements from both inputs in sequence</returns>
    /// <remarks>
    /// Handles four cases:
    /// 1. (a₁,a₂) ⊕ (b₁,b₂) → (a₁,a₂,b₁,b₂)
    /// 2. (a₁,a₂) ⊕ b → (a₁,a₂,b)
    /// 3. a ⊕ (b₁,b₂) → (a,b₁,b₂)
    /// 4. a ⊕ b → (a,b)
    /// 
    /// Examples:
    /// - combine (tuple [x;y]) (tuple [1;2]) = tuple [x;y;1;2]
    /// - combine (tuple [x;y]) z = tuple [x;y;z]
    /// - combine x (tuple [1;2]) = tuple [x;1;2]
    /// - combine x y = tuple [x;y]
    /// </remarks>
    let combine (a:Expression) (b:Expression) =
        match a, b with
        | Tupled l1, Tupled l2 ->
            Tupled (l1 @ l2)
        | Tupled l1, b -> 
            Tupled (l1 @ [b])
        | a, Tupled l2 ->
            Tupled (a::l2) 
        | _ -> Tupled [a;b]
         
//========================

/// <summary>
/// Active pattern that matches function expressions and extracts the function and argument information.
/// </summary>
/// <remarks>
/// This pattern matches expressions of the form:
/// - FunctionN(Func, [f;x;fx]) where:
///   f is the function name/identifier
///   x is the parameter(s)
///   fx is the function body
/// 
/// Returns:
/// - Some(f,x,fx) when matched
/// - None when not a function expression
/// 
/// Examples:
/// - f(x) = x + 1 matches as Some(f, x, x+1)
/// - f(x,y) = x*y matches as Some(f, (x,y), x*y) 
/// - 2+2 returns None
/// </remarks>
let (|IsFunctionExpr|_|) = function 
    | FunctionN(Func, [ f;x; fx ]) -> Some(f,x,fx)
    | _ -> None

/// <summary>
/// Active pattern matching a function expression with only a name and argument (no body), returning (name, argument).
/// </summary>
let (|IsFunctionExprNameOnly|_|) = function
    | FunctionN(Func, [ f;x ]) -> Some(f,x)
    | _ -> None
    
/// <summary>
/// Active pattern that matches a function expression with optional body, returning (name, params, optional body).
/// </summary>
let (|IsFunctionExprAny|_|) = function
    | FunctionN(Func, [ f; x; fx ]) -> Some(f,x,Some fx)
    | FunctionN(Func, [ f; x ]) -> Some(f,x,None)
    | _ -> None

/// <summary>
/// Active pattern that wraps any expression as a FuncType: Function, Power, or Identity with its argument.
/// </summary>
let (|AsFunction|_|) input =
     match input with
     | Function(f, x) -> Some(FuncType.Function f,x)
     | Power(x,n) -> Some(FuncType.Power n,x)
     | f -> Some(FuncType.Identity, f)

/// This active pattern matches a Probability expression with only the function name and its argument (in that order)
let (|IsProb|_|) input =
    /// <summary>Extracts the inner argument from a probability expression.</summary>
    let inner = function
        | FunctionN(Probability, nm::x::_) -> Some(nm, x) 
        | Product [FunctionN(Probability, nm::x::_); FunctionN(Probability, nm2::x2::_)] -> 
            Some (symbol $"{nm} and {nm2}", Tuples.combine x x2)
        | _ -> None
            
    match input with
     | Definition(px, _, _) -> inner px
     | px -> inner px

/// This active pattern matches a Conditional Probability expression with only the function name and its argument and the conditioned on variable
///  (in that order)
let (|IsCondProb|_|) input =
     match input with
     | FunctionN(Probability, [Identifier (Symbol nm); x; y]) -> Some(nm,x,y)
     | Definition(FunctionN(Probability, [Identifier (Symbol nm); x; y]), _, _) -> Some(nm,x,y)
     | _ -> None

/// <summary>
/// Active pattern matching an Expectation function, returning (expression, distribution).
/// </summary>
let (|IsExpectation|_|) input =
     match input with
     | FunctionN(Function.Expectation, [x; p]) -> Some(x, p)
     | _ -> None

/// <summary>
/// Active pattern matching a Choose (binomial coefficient) function, returning (n, k).
/// </summary>
let (|Binomial|_|) input =
     match input with
     | FunctionN(Choose, [n;k]) -> Some(n,k)
     | _ -> None

/// <summary>
/// Active pattern matching an indefinite Integral function, returning (expression, variable).
/// </summary>
let (|IsIntegral|_|) = function
     | FunctionN(Integral, [ x; dx ]) -> Some(x,dx)
     | _ -> None

/// <summary>
/// Active pattern matching a definite Integral function, returning (expression, variable, lower, upper).
/// </summary>
let (|IsDefiniteIntegral|_|) = function
     | FunctionN(Integral, [ x; dx;a;b ]) -> Some(x,dx,a,b)
     | _ -> None

/// <summary>
/// Active pattern matching a Matrix generic expression, returning the inner expression.
/// </summary>
let (|IsMatrix|_|) = function
     | Generic(x,GenericExpressionType.Matrix) -> Some(x)
     | _ -> None

/// <summary>
/// Active pattern matching a Vector generic expression, returning the inner expression.
/// </summary>
let (|IsVector|_|) = function
    | Generic(x,GenericExpressionType.Vector) -> Some(x)
    | _ -> None

/// This active pattern matches a function expression with a derivative operator and its argument.
/// It returns a tuple with the derivative operator, the variable with respect to which the derivative is taken, and the differential.
/// If the input does not match this pattern, it returns None.
let (|IsDerivative|_|) = function
    | FunctionN(PartialDerivative as f, [ x; dx ])
    | FunctionN(Gradient as f, [x; dx])
    | FunctionN(Derivative as f, [ x; dx ]) -> Some(f, x,dx)
    | _ -> None

/// <summary>
/// Active pattern matching an nth-order derivative (including partial), returning (operator, expression, variable, order).
/// </summary>
let (|IsNthDerivative|_|) = function
    | FunctionN(Derivative as f, [ x; dx; n ]) -> Some(f, x,dx,n)
    | FunctionN(PartialDerivative as f, [ x; dx; n ]) -> Some(f, x,dx,n)
    | _ -> None

/// <summary>
/// Active pattern matching a total Derivative, returning (expression, variable).
/// </summary>
let (|IsTotalDerivative|_|) = function
    | FunctionN(Derivative, [ x; dx ]) -> Some(x,dx)
    | _ -> None

/// <summary>
/// Active pattern matching a PartialDerivative, returning (expression, variable).
/// </summary>
let (|IsPartialDerivative|_|) = function
    | FunctionN(PartialDerivative, [ x; dx ]) -> Some(x,dx)
    | _ -> None

/// <summary>
/// Active pattern matching a Gradient function, returning (expression, variable).
/// </summary>
let (|IsGradient|_|) = function
    | FunctionN(Gradient, [ x; dx ]) -> Some(x,dx)
    | _ -> None

/// <summary>
/// Active pattern matching a Limit function, returning (variable, limit point, expression).
/// </summary>
let (|IsLimit|_|) = function
    | FunctionN(Limit, [var;lim;x])  -> Some(var,lim,x)
    | _ -> None

/// <summary>
/// Active pattern matching a SumOver summation, returning (fx, var, start, stop).
/// </summary>
let (|Summation|_|) input =
     match input with
     | FunctionN(SumOver, [fx;var;start; stop]) -> Some(fx,var,start, stop)
     | _ -> None

/// <summary>
/// Active pattern matching a SumOver summation, returning (fx, var) regardless of bounds.
/// </summary>
let (|SummationVar|_|) input =
     match input with
     | FunctionN(SumOver, [fx;var]) -> Some(fx,var)
     | FunctionN(SumOver, [fx;var;_; _]) -> Some(fx,var)
     | _ -> None

/// <summary>
/// Active pattern matching a SumOver summation, returning the term fx regardless of other parameters.
/// </summary>
let (|SummationTerm|_|) input =
     match input with
     | FunctionN(SumOver, [fx]) -> Some(fx)
     | FunctionN(SumOver, [fx;_;_;_]) -> Some(fx)
     | FunctionN(SumOver, [fx;_]) -> Some(fx)
     | _ -> None

/// <summary>
/// Active pattern matching a ProductOver expression, returning (fx, var, start, stop).
/// </summary>
let (|Products|_|) input =
    match input with
    | FunctionN(ProductOver, [fx;var;start; stop]) -> Some(fx,var,start, stop) 
    | _ -> None

/// <summary>
/// Active pattern matching a ProductOver expression, returning (fx, var) regardless of bounds.
/// </summary>
let (|ProductsVar|_|) input =
    match input with
    | FunctionN(ProductOver, [fx;var]) -> Some(fx,var) 
    | FunctionN(ProductOver, [fx;var;_; _]) -> Some(fx,var)
    | _ -> None

/// <summary>
/// Active pattern matching a ProductOver expression, returning the term fx regardless of other parameters.
/// </summary>
let (|ProductsTerm|_|) input =
    match input with
    | FunctionN(ProductOver, [fx]) -> Some(fx) 
    | FunctionN(ProductOver, [fx;_;_;_]) -> Some(fx)
    | FunctionN(ProductOver, [fx;_]) -> Some(fx)
    | _ -> None

/// <summary>
/// Active pattern matching an Indexed expression, returning the base expression.
/// </summary>
let (|IsIndexed|_|) input =
    match input with 
    | FunctionN(Indexed, w::_) -> Some w 
    | _ -> None

/// <summary>
/// Identifies the fixed context of a linear symbolic operator.
/// </summary>
type LinearFnContext =
    | TotalDerivativeContext of dx: Expression
    | PartialDerivativeContext of dx: Expression
    | IntegralContext of dx: Expression
    | SummationContext of var: Expression * start: Expression * stop: Expression
    | ExpectationContext of distribution: Expression

/// <summary>
/// Active pattern matching linear functions and their fixed context for the superposition principle.
/// </summary>
let (|IsLinearFnWithContext|_|) input =
    match input with
    | IsTotalDerivative(e, dx) -> Some(TotalDerivativeContext dx, e, diff dx)
    | IsPartialDerivative(e, dx) -> Some(PartialDerivativeContext dx, e, pdiff dx) 
    | IsIntegral(e, dx) -> Some(IntegralContext dx, e, integral dx)
    | Summation(fx, var, start, stop) -> Some(SummationContext(var, start, stop), fx, summation var start stop)
    | IsExpectation(e, p) -> Some(ExpectationContext p, e, expectation p)
    | _ -> None

/// <summary>
/// Active pattern matching linear functions for the superposition principle: f(a+b) = f(a)+f(b).
/// </summary>
let (|IsLinearFn|_|) input =
    match input with
    | IsLinearFnWithContext(_, inner, rebuild) -> Some(inner, rebuild)
    | _ -> None

/// <summary>
/// Active pattern matching a sealed (Id) expression, returning the inner expression.
/// </summary>
let (|IsSealed|_|) input =
    match input with
    | Id(x,_) -> Some(x)
    | _ -> None

/// <summary>
/// Active pattern matching a Power expression, returning (base, exponent).
/// </summary>
let (|IsPower|_|) input = 
    match input with
    | Power(x,n) -> Some(x,n)
    | _ -> None

//========================
  
//checks if is derivative or nth derivative already, if nth make nth+1, if not wrap, if derivative make nth

/// <summary>
/// Generalizes derivative operations by handling nested derivatives and combining them.
/// </summary>
/// <param name="D">The derivative operation function (either diff or pdiff)</param>
/// <param name="expr">The expression to differentiate</param>
/// <returns>The simplified derivative expression</returns>
/// <remarks>
/// This function handles three cases:
/// 1. Simple derivatives: Applies the derivative operation directly
/// 2. Nested derivatives with same variable: Combines into nth derivative
/// 3. Nth derivatives with same variable: Increments the order
/// 
/// Examples:
/// - d/dx(d/dx(f)) -> d²f/dx²
/// - d/dx(d²f/dx²) -> d³f/dx³
/// - ∂/∂x(∂f/∂x) -> ∂²f/∂x²
/// </remarks>
let gdiffn1 D expr =
    match D expr with 
    | IsDerivative(_, _, dxOuter) ->  
        match expr with
        | IsDerivative(fn, f, dx) when dx = dxOuter ->
            match fn with 
            | Derivative -> diffnth 2 dx f
            | PartialDerivative -> pdiffnth 2 dx f
            | _ -> D expr 
        | IsNthDerivative(fn, f, dx, n) when dx = dxOuter ->
            match fn with 
            | Derivative -> diffnth (n+1) dx f
            | PartialDerivative -> pdiffnth (n+1) dx f
            | _ -> D expr
        | _ -> D expr
    | _ -> D expr

/// <summary>Partial derivative that handles nesting (combines repeated derivatives into nth order).</summary>
let pdiffn dx x = gdiffn1 (pdiff dx) x
/// <summary>Total derivative that handles nesting (combines repeated derivatives into nth order).</summary>
let diffn dx x = gdiffn1 (diff dx) x
//==============

/// <summary>
/// Static factory for creating summation expressions with the Σ symbol.
/// </summary>
type Summations() =
    /// <summary>
    /// Creates a summation from var=start to stop of fx.
    /// </summary>
    static member Σ(var, start, stop, fx) = summation var start stop fx
    /// <summary>
    /// Creates a summation over var of fx (bounds unspecified).
    /// </summary>
    static member Σ(var, fx) = FunctionN(SumOver, [fx;var])

/// <summary>
/// Probability expression utilities: extracting expectations, inner probabilities, conditional variables, and converting conditional to joint probabilities.
/// </summary>
module Prob =
    /// <summary>Extracts the distribution from an Expectation expression.</summary>
    let expectationsDistribution = function
        | IsExpectation (_, px) -> px
        | _ -> Undefined

    /// <summary>Extracts the inner probability variable from an Expectation expression.</summary>
    let expectationsInnerProb = function
        | IsExpectation (_, IsProb (_, x)) -> x
        | _ -> Undefined

    let inner = function
        | IsProb (_, x) -> x
        | _ -> Undefined

    /// <summary>Determines whether an expression is a probability expression.</summary>
    let isProb = function | IsProb _ -> true | _ -> false

    /// <summary>Determines whether an expression is an expectation expression.</summary>
    let isExpectation = function IsExpectation _ -> true | _ -> false  

    /// <summary>Extracts the variable(s) from a probability expression, handling conditional and joint cases.</summary>
    let getVariable = 
        let getinner = function 
            | IsProb(_, x) -> Some x
            | IsCondProb(_, x, Tupled l) -> Some (tuple (List.distinct (x :: l)))
            | IsCondProb(_, Tupled l, x) -> Some (tuple (List.distinct (l @ [x])))
            | IsCondProb(_, Tupled l, Tupled l') -> Some (tuple (List.distinct (l @ l')))
            | IsCondProb(_, x, theta) -> Some (tuple (List.distinct [x; theta]))
            | _ -> None
        function 
        | Definition(px, _, _) -> getinner px
        | px -> getinner px

    /// <summary>Extracts the (variable, condition) pair from a conditional probability expression.</summary>
    let getVariableConditional =  
        let getinner = function 
            | IsCondProb(_, x,y) -> Some (x,y)
            | _ -> None
        function 
        | Definition(px, _, _) -> getinner px
        | px -> getinner px      


    /// <summary>Converts a conditional probability P(A|B) to a joint ratio P(A∩B)/P(B).</summary>
    let condToJoint = function
        | IsCondProb(n, x, theta) ->
            probn n (tuple [x; theta]) / probn n theta
        | IsCondProb(n, Tupled l, theta) ->
            probn n (tuple (l @ [theta])) / probn n theta
        | IsCondProb(n, x, Tupled l) ->
            probn n (tuple (x :: l)) / probn n (tuple l) 
        | IsCondProb(n, Tupled l, Tupled l') ->
            probn n (tuple (l @ l')) / probn n (tuple l')
        | _ -> Undefined


//////////

/// <summary>Converts a string matrix to a LaTeX table string with column headers.</summary>
let toLatexTableString colheaders (t: string[][]) =
    let colhtext =
        colheaders
        |> List.map (fun s -> "\\text{ " + s + " }")
        |> String.concat " & "

    let colformat = Array.replicate (t[0].Length) "c"

    let header =
        $"""\begin{{array}}{{|{String.concat "|" colformat}}}"""
        + "\n"

    let format =
        t
        |> Array.map (String.concat " & ")
        |> String.concat "\\\\\n"

    let footer = "\n\\end{array}"

    header
    + colhtext
    + "\\\\\n\hline\n"
    + format
    + footer


/// <summary>Wraps a string in \text{} for LaTeX or returns it as-is for infix format.</summary>
let fmttext (s: string) = 
    if expressionFormat = LatexFormat then $"\\text{{{s}}}"
    else s



