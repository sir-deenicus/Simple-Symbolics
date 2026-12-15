module MathNet.Symbolics.Summation

open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.NumberProperties
open MathNet.Symbolics.Core
open Utils
open Operators
open Prelude.Common
open NumberProperties

///Adjusts summation to have a start, stop or var if it does not already
let adjustSummationTo var start stop = function
  | FunctionN (SumOver,[p; v]) ->
       summation v start stop p
  | FunctionN (SumOver,[p]) ->
       summation var start stop p
  | x -> x

let isSummation = function | Summation _ -> true | _ -> false

let extractSumConstants = function
  | FunctionN (SumOver,[p; var]) ->
       Structure.extractNonVariablesAndApplyF var (fun x -> Summations.Σ(x, var)) p
  | Summation(p,v,start,stop) ->
       Structure.extractNonVariablesAndApplyF v (summation v start stop) p
  | x -> x

let expandSummation = function
    | Summation(Sum _ as s,v,start,stop) ->
         Structure.mapRootList (summation v start stop) s
    | x -> x

///merge summations in a sum that have the same parameters, eg Σ x + Σ y to Σ (x+y)
let mergeSummationsInSum =
    let getSummation =
        function
        | Summation(fx, v, s, stop) -> fx, (v, s, stop)
        | _ -> failwith "Unexpected error in getsummation"
    function
    | Sum es ->
        let sums, nonsum = //split to sums and non-sums
            List.partition (function
                | Summation _ -> true
                | _ -> false) es
        Sum //group by summation parameters
            [ for ((v, s, stop), l) in List.groupBy (getSummation >> snd) sums ->
                Σ v s stop (Sum (List.map (getSummation >> fst) l)) ] //need to extract inside content of summation
        + Sum(nonsum)
    | x -> x

let simplifySums =
    function
    | Summation(n, _, start, stop) when Expression.isNumber n && start = 1Q ->
        n * stop
    | Summation((Identifier _ as x), var, start, stop)
        when start = 1Q && x <> var ->
        x * stop
    | Summation(Identifier _ as x, var, start, n) when start = 1Q && x = var ->
        (Product [ n; n + 1 ]) / 2
    | Summation(Power(Identifier _ as x, p), var, start, n) as expr
        when start = 1Q && x = var ->
        if p = 2Q then (Product [ n; n + 1; 2 * n + 1 ]) / 6
        elif p = 3Q then ((Product [ n; n + 1 ]) / 2) ** 2
        else expr
    | Summation(Product [d;k], var, start, n)
    | Summation(Product [k;d], var, start, n)
        when (start = 0Q || start = 1Q) && k = var && not (containsVar var d) && not(isInfinity n) ->
        (n+1) * (n * d)/2
    | Summation(Sum [a; Product [d;k]], var, start, n)
    | Summation(Sum [a; Product [k;d]], var, start, n)
        when start = 1Q && k = var && not (containsVar var a) && not (containsVar var d) && not(isInfinity n) ->
        n * (2 * a + (n+1) * d)/2
    | Summation(Sum [a; Product [d;k]], var, start, n)
    | Summation(Sum [a; Product [k;d]], var, start, n)
        when start = 0Q && k = var && not (containsVar var a) && not (containsVar var d) && not(isInfinity n) ->
        (n+1) * (2 * a + n * d)/2
    // The quotient divides by 1 - r, so the ratio must be a number other than 1. A symbolic
    // ratio may be 1.
    | Summation(Power(Number ratio as r,k), var, start, n)
        when start = 0Q && k = var && ratio <> 1N && not(isInfinity n) -> ((1-r**(n+1))/(1-r))
    | Summation(Product [Power(Number ratio as r,k); a], var, start, n)
    | Summation(Product [a; Power(Number ratio as r,k)], var, start, n)
        when start = 0Q && k = var && ratio <> 1N && not (containsVar var a) && not(isInfinity n) ->
        a * ((1-r**(n+1))/(1-r))
    | Summation(f, var, start, stop)
        when start = 1Q && not(containsVar var f) ->
        f * stop
    | x -> x

/// condition: r <= 1, r > 0
let simplifyGeometricSum =
    function
    | Summation(Power(r,k), var, start, n)
        when start = 0Q && k = var ->
        if n = infinity then 1/(1-r)
        else (1-r**(n+1))/(1-r)
    | Summation(Product [Power(r,k); a], var, start, n)
    | Summation(Product [a; Power(r,k)], var, start, n)
        when start = 0Q && k = var ->
        if n = infinity then a * (1/(1-r))
        else a * (1-r**(n+1))/(1-r)
    | x -> x


let quadraticSequenceNth n sequence =
    let sndDiff = sequence |> pairwiseDiff |> pairwiseDiff
    let u1, u2 = Seq.head sequence, Seq.head (Seq.tail sequence)
    maybe {
        let! _ = Expression.toFloat u1
        match (set (Seq.map Expression.forceToFloat sndDiff)).Count with
        | 1 ->
            let d = Seq.head sndDiff
            let a = d/2Q
            let b = -3*a + (u2 - u1)
            let c = -(a + b) + u1
            return a * n**2Q + b * n + c
        | _ -> return! None
    }

/// condition: n >= 0
let binomialTheorem = 
    printfn "n >= 0"
    function
    | Summation
        (Product
           [Power (b,k2);
            Power (a, Sum [Product [Number _ as neg1; k]; n]);
            Binomial(n2,k3)], k4, start, n3)
    | Summation
        (Product
           [Power (a, Sum [Product [Number _ as neg1; k]; n]);
            Power (b,k2); Binomial(n2,k3)], k4, start, n3)
        when k = k2 && k2 = k3 && k3 = k4 &&
             neg1 = -1Q && start = 0Q &&
             n = n2 && n2 = n3 -> (a + b)**n
    | Summation(Product [ Power(r,k2); Binomial(n,k)], k3, start, n2)
        when k = k2 && k2 = k3 && start = 0Q && n = n2 -> (1+r)**n
    | Summation(Binomial(n,k), k2, start, n2)
        when k = k2 && start = 0Q && n = n2 -> 2Q ** n
    | Summation(Product [ k2; Binomial(n,k)], k3, start, n2)
        when k = k2 && k2 = k3 && start = 0Q && n = n2 -> n * 2Q**(n-1)
    | x -> x

let rewriteAsExpectation = function
    | FunctionN(SumOver,x::_) as f ->
        maybe {
            let! p = Structure.first Prob.isProb x
            let! x' = Structure.recursiveFilter ((<>) p) x
            return (expectation p x')
        } |> Option.defaultValue f
    | f -> f

let rewriteExpectationAsSum = function
    | IsExpectation(expr, distr) ->
        match Structure.first Expression.isVariable (Prob.inner distr) with
        | Some dx -> FunctionN(SumOver, [(distr * expr);dx])
        | None -> FunctionN(SumOver, [(distr * expr)])
    | f -> f

let addBounds support =
    function
    | FunctionN(SumOver, [ term; summed ]) ->
        support
        |> List.sumBy (fun value -> replaceSymbolWith value summed term)
    | FunctionN(SumOver, [ term ]) -> term
    | other -> other

//computing entropies of discrete distributions with summation.
let relativeEntropy px qx = 
    //KL divergence D(p||q) = sum_x p(x) log(p(x)/q(x))
    match px, qx with
    | (IsProb _) as px, (IsProb _ as qx) -> 
        match Prob.getVariable px with
        | Some v -> Summations.Σ(v, px * ln (px / qx))
        | None -> undefined
    | (Definition(IsProb _ as px, inner, s1), Definition(IsProb _ as qx, inner2, s2)) -> 
        match Prob.getVariable px with
        | Some v -> Definition(Summations.Σ(v, px * ln (px / qx)), Summations.Σ(v, inner * ln (inner / inner2)), $"Relative entropy of {s1} and {s2}")
        | None -> undefined
    | _ -> undefined

let rewriteAsKLDivergence = function
    | (IsExpectation(IsLogRatio(px, qx), p) as f) when p = px -> define (klDivergence px qx) f
    | (FunctionN(SumOver, [IsRelativeEntropyTerm(px, qx); _]) as f)
    | (FunctionN(SumOver, [IsRelativeEntropyTerm(px, qx); _; _; _]) as f) -> define (klDivergence px qx) f
    | f -> f
        
let mutualInformation px py pxy =
    //I(X;Y) is the KL divergence between the joint distribution and the product of the marginals.
    relativeEntropy pxy (px * py)

///<summary>
/// Computes the discrete conditional entropy of Y given X. H(Y|X) = sum_x sum_y p(x,y) log(p(x,y)/p(x))
/// </summary>
/// <param name="cpyx">The conditional distribution of Y given X</param>
/// <returns>The conditional entropy of Y given X</returns>
let conditionalEntropy cpyx =
    match cpyx with
    | IsCondProb _ ->
        let jp = Prob.condToJoint cpyx
        match Prob.getVariable cpyx with
        | Some v -> Summations.Σ(v, Rational.numerator jp * ln jp)
        | None -> undefined  
    | _ -> undefined

///<summary>
/// An alternate way of computing discrete conditional entropy from joint and marginal distributions.
/// </summary>
/// <param name="jpxy">The joint distribution of X and Y</param>
/// <param name="py">The marginal distribution of Y</param>
/// <param name="px">The marginal distribution of X</param>
/// <returns>The conditional entropy of Y given X</returns>
let conditionalEntropy2 jpxy py px =
    match jpxy, py, px with
    | (IsProb _ as jpxy), (IsProb _ as py), (IsProb _ as px) ->
        match Prob.getVariable jpxy with 
        | Some v -> Summations.Σ(v, jpxy * ln (jpxy / (px * py)))
        | None -> undefined   
    | Definition(IsProb _ as jpxy, jpinner, s1), Definition(IsProb _ as py, pyinner, s2), Definition(IsProb _ as px, pxinner, s3) ->
            match Prob.getVariable jpxy with 
            | Some v -> Definition(Summations.Σ(v, jpxy * ln (jpxy / (px * py))), Summations.Σ(v, jpinner * ln (jpinner / (pyinner * pxinner))), $"Conditional entropy of {s1} given {s2} and {s3}")
            | None -> undefined
    | _ -> undefined

let entropy p = 
    //H(X) = -sum_x p(x) log(p(x))
    match p with
    | IsProb _ as p -> 
        match Prob.getVariable p with
        | Some v -> Summations.Σ(v, p * ln p)
        | None -> undefined   
    | Definition(IsProb _ as p, inner, s) -> 
        match Prob.getVariable p with
        | Some v -> Definition(Summations.Σ(v, p * ln p), Summations.Σ(v, inner * ln inner), $"Entropy of {s}")
        | None -> undefined   
    | _ -> undefined

let crossentropy p q = 
    //H(P,Q) = -sum_x p(x) log(q(x))
    match p, q with
    | (IsProb _ as p), (IsProb _ as q) -> 
        match Prob.getVariable p with
        | Some v -> -Summations.Σ(v, p * ln q)
        | None -> undefined
    | (Definition(IsProb _ as p, inner, s1), Definition(IsProb _ as q, inner2, s2)) ->
        match Prob.getVariable p with
        | Some v -> Definition(-Summations.Σ(v, p * ln q), -Summations.Σ(v, inner * ln inner2), $"Cross entropy of {s1} and {s2}")
        | None -> undefined
    | _ -> undefined

let expandVarianceExpectation = function
    | IsExpectation
        (Power (Sum [Product [Number n; IsExpectation(x1, p1)]; x2], p),p2) when n = -1N && p = 2Q ->
            expectation p1 (x1**2Q) - (expectation p2 x2)**2Q
    | x -> x
