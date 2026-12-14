module MathNet.Symbolics.Differentiation

open Core
open MathNet.Symbolics
open Utils
open NumberProperties
open Prelude.Common
open MathNet.Symbolics.Core

[<RequireQualifiedAccess>]
type EvalMethod = 
    | None 
    | Simplify
    | Numeric

///Given an input expression that's a Leibniz notation expression of the derivative of a function, calculates its derivative.
let evalDerivative =
    function
    | IsDerivative(_, f, dx) -> Calculus.differentiate2 dx f
    | IsNthDerivative(_, f, dx, AsBigInteger n) -> repeat (int n) (Calculus.differentiate2 dx) f
    | f -> f

///Recursively evaluates all derivative notation expressions in expression. see also Dx shorthand.
let evalDerivativeExprs = Structure.recursiveMap evalDerivative >> Expression.simplify

///calculates (partial) derivative of given expression, compare with diff which wraps an expression in leibniz differentiation notation
let D dx e = e |> Calculus.differentiate2 dx |> Expression.simplify

let internal coordinatePartials (coordinates: Expression[]) expression =
    coordinates |> Array.map (fun coordinate -> D coordinate expression)

// Module functions take the coordinates first, so a caller can write v |> Differentiation.jacobian coordinates.
// Differentiating with respect to coordinates appends one covariant (Down) slot, last.
// For a scalar f the result is the row vector of components of df, which is also the 1×n Jacobian.
// For a vector the result is the Jacobian matrix, one row per component and one column per coordinate.
// The name is differential rather than gradient because a gradient needs the inverse metric to raise the index.
// gradient assumes the identity metric; gradientWith raises the index with the inverse of a given metric.
// A Matrix carries no variance, so a caller who needs variance at rank two uses a tensor.
// The functions share one map of D over the coordinates, which a tensor partial can reuse.

/// Returns the differential as a row vector in coordinate order.
let differential (coordinates: LinearAlgebra.Vector<Expression>) (expression: Expression) : LinearAlgebra.Vector<Expression> =
    let entries = coordinatePartials coordinates.AsArray expression
    LinearAlgebra.Vector<Expression>(entries, InternalFormat = LinearAlgebra.VectorFormat.Row)

/// Returns the Jacobian with components as rows and coordinates as columns.
let jacobian (coordinates: LinearAlgebra.Vector<Expression>) (components: LinearAlgebra.Vector<Expression>) : LinearAlgebra.Matrix<Expression> =
    if components.Length = 0 then
        invalidArg (nameof components) "At least one component is required."

    components.AsArray
    |> Array.map (coordinatePartials coordinates.AsArray)
    |> LinearAlgebra.Matrix<Expression>

/// Returns the Cartesian gradient as a column vector in coordinate order.
let gradient (coordinates: LinearAlgebra.Vector<Expression>) (expression: Expression) : LinearAlgebra.Vector<Expression> =
    let entries = coordinatePartials coordinates.AsArray expression
    LinearAlgebra.Vector<Expression>(entries, InternalFormat = LinearAlgebra.VectorFormat.Column)

/// Returns the gradient under a metric, the inverse metric times the differential, as a column vector.
let gradientWith (metric: LinearAlgebra.Matrix<Expression>) (coordinates: LinearAlgebra.Vector<Expression>) (expression: Expression) : LinearAlgebra.Vector<Expression> =
    let n = coordinates.Length
    if metric.AsArray.Length <> n || metric.AsArray |> Array.exists (fun row -> row.Length <> n) then
        invalidArg (nameof metric) $"The metric must be {n}×{n}, one row and one column per coordinate."

    let raised = LinearAlgebra.Matrix.inverse metric * differential coordinates expression
    let entries = Array.map Expression.simplify raised.AsArray
    LinearAlgebra.Vector<Expression>(entries, InternalFormat = LinearAlgebra.VectorFormat.Column)

/// Overloads that forward to the coordinate derivative functions above.
type CoordinateDerivative () =
    /// Returns the differential of a scalar.
    static member Of(coordinates, expression: Expression) = differential coordinates expression
    /// Returns the Jacobian of a vector.
    static member Of(coordinates, components: LinearAlgebra.Vector<Expression>) = jacobian coordinates components
    /// Returns the Cartesian gradient.
    static member Gradient(coordinates, expression) = gradient coordinates expression
    /// Returns the gradient under a metric.
    static member Gradient(metric, coordinates, expression) = gradientWith metric coordinates expression
 
///short-hand for evalDerivativeExprs which recursively evaluates all derivative notation expressions in expression.
let Dx = evalDerivativeExprs
  
/// <summary>
/// Newton's method is an iterative method for finding the roots of a differentiable function f, which are the values of x such that f(x) = 0. 
/// The method starts with a guess x0 for a root of f, and repeatedly improves the guess by Newton's method formula: x_{n+1} = x_n - f(x_n)/f'(x_n), 
/// where f' is the derivative of f. The function newtonsMethodAux implements Newton's method for finding the roots of a function f. 
/// </summary>
/// <param name="evalMethod">The method used to evaluate the function. None means no evaluation, Simplify means full simplification, Numeric means numeric evaluation.</param>
/// <param name="symbol">The symbol with respect to which the derivative is taken.</param>
/// <param name="iters">The number of iterations to perform.</param>
/// <param name="f">The function to find the roots of.</param>
/// <param name="x0">The initial guess for the root.</param>
/// <returns>The root of the function f.</returns>
let newtonsMethodAux evalMethod symbol iters f x0 =
    let eval =
        match evalMethod with
        | EvalMethod.None -> id
        | EvalMethod.Simplify -> Expression.fullSimplify
        | EvalMethod.Numeric -> Expression.toFloat >> Option.get >> ofFloat
         
    let fx = Fn.toFn f 
    let fx' = Fn.toFn (D symbol f) 

    let rec loop n x =
        if n = 0 then x
        else 
            eval(x - (fx x / fx' x))  
            |> loop (n - 1) 
    loop iters x0

/// <summary>
/// Newton's method is an iterative method for finding the roots of a differentiable function f, which are the values of x such that f(x) = 0. 
/// The method starts with a guess x0 for a root of f, and repeatedly improves the guess by Newton's method formula: x_{n+1} = x_n - f(x_n)/f'(x_n), 
/// where f' is the derivative of f. The function newtonsMethod implements Newton's method for finding the roots of a function f in numeric (and not symbolic) mode. 
/// </summary>
/// <param name="symbol">The symbol with respect to which the derivative is taken.</param>
/// <param name="iters">The number of iterations to perform.</param>
/// <param name="f">The function to find the roots of.</param>
/// <param name="x0">The initial guess for the root.</param>
/// <returns>The root of the function f.</returns>
let newtonsMethod symbol iters f x0 = newtonsMethodAux EvalMethod.Numeric symbol iters f x0

/// <summary>
/// Computes the derivative of a composition of two functions using the chain rule.
/// </summary>
/// <param name="dx">The variable with respect to which the derivative is taken.</param>
/// <param name="f">The outer function.</param>
/// <param name="g">The inner function.</param>
/// <returns>A function that represents the derivative of the composition of f and g.</returns>
let chainrule dx f g =  
    let u = !"u_{chain.sub}"
    fun x ->
        diff u (f u) * diff dx (g x)
        |> replaceSymbolWith (g x) u