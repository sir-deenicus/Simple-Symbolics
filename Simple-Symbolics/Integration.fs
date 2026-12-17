module MathNet.Symbolics.Integration

open MathNet.Symbolics
open System.Numerics
open MathNet.Numerics
open MathNet
open Operators
open Core
open Core.Vars
open Utils
open MathNet.Symbolics.Differentiation
open Prelude.Common
open NumberProperties
open Summation
open MathNet.Symbolics.Core
open Expression
open Equations
 
module Expression =
    let isIntegral = function IsIntegral _ -> true | _ -> false

let integratePolynomExpr m n e = e ** (n + 1Q) / (m * (n + 1Q))
 
let intFuncStraight =
    function
    | Function(Cos, (x)) -> Function(Sin, x)
    | Function(Sin, x) -> -Function(Cos, x)
    | Function(Tan, x) -> -ln (cos x)
    | Function(Ln, x) -> x * Function(Ln, x) - x
    | Function(Log, x) -> x * Function(Log, x) - x / ln 10Q
    | Function(Exp, x) -> Function(Exp, x)
    | _ -> failwith "function unmet"

let rec private tryAffine x expr =
    if not (containsVar x expr) then Some(0Q, expr)
    elif expr = x then Some(1Q, 0Q)
    else
        match expr with
        | Sum terms ->
            let rec loop mAcc bAcc = function
                | [] -> Some(mAcc, bAcc)
                | term :: rest ->
                    match tryAffine x term with
                    | Some(m, b) -> loop (mAcc + m) (bAcc + b) rest
                    | None -> None
            loop 0Q 0Q terms
        | Product _ ->
            let k, rest = Algebraic.separateFactors x expr
            if rest = expr then None
            else
                tryAffine x rest |> Option.map (fun (m, b) -> k * m, k * b)
        | _ -> None

let extractLinearComponentTest x ex =
    match tryAffine x ex with
    | Some(m, _) when m <> 0Q -> Ok(m, Polynomial.collectTerms x ex)
    | _ -> Error "Expression is not linear in the integration variable"

let extractLinearComponent x ex =
    match extractLinearComponentTest x ex with
    | Ok r -> r
    | Error e -> failwith e

/// Coefficient * ∫ Integrand dx: an integral the backbone could not finish. Coefficient is free of x.
type internal Residual = { Coefficient: Expression; Integrand: Expression }

/// Finished + Σ Coefficient * ∫ Integrand dx. The primitive is complete when Residuals is empty.
type internal IntegrationResult = { Finished: Expression; Residuals: Residual list }

module internal IntegrationResult =
    let integrated e = { Finished = e; Residuals = [] }
    let held f = { Finished = 0Q; Residuals = [ { Coefficient = 1Q; Integrand = f } ] }
    let scale k r =
        { Finished = k * r.Finished
          Residuals = r.Residuals |> List.map (fun d -> { d with Coefficient = k * d.Coefficient }) }
    let sum results =
        { Finished = results |> List.sumBy (fun r -> r.Finished)
          Residuals = results |> List.collect (fun r -> r.Residuals) }
    let toExpression x r =
        r.Finished + List.sum [ for d in r.Residuals -> d.Coefficient * integral x d.Integrand ]

type private AssumptionContext =
    { Assumptions: Expression list
      Parsed: Equations.AssumptionSet }

let private buildContext assumptions =
    { Assumptions = assumptions
      Parsed = Equations.parseAssumptions assumptions }

let private classifyRealIn ctx expr =
    NumberProperties.Expression.classifyRealWith (Equations.realDomainLookup ctx.Parsed.Intervals) expr

let private isRealIn ctx expr =
    classifyRealIn ctx expr <> NumberProperties.Expression.Unknown

let rec private strictSignIn ctx expr =
    match InEquality.strictSign ctx.Parsed.Intervals expr with
    | Some _ as sign -> sign
    | None ->
        match expr with
        | Function(Exp, arg) when isRealIn ctx arg -> Some InEquality.Positive
        | Power(b, e) when strictSignIn ctx b = Some InEquality.Positive && isRealIn ctx e ->
            Some InEquality.Positive
        | Power(b, Number n) when n.IsInteger && n.Numerator.IsEven && isRealIn ctx b && isNotEqualNumber ctx b 0N ->
            Some InEquality.Positive
        | Product factors ->
            let combine current factor =
                match current, strictSignIn ctx factor with
                | Some sign, Some InEquality.Positive -> Some sign
                | Some InEquality.Positive, Some InEquality.Negative -> Some InEquality.Negative
                | Some InEquality.Negative, Some InEquality.Negative -> Some InEquality.Positive
                | _ -> None
            List.fold combine (Some InEquality.Positive) factors
        | Sum terms when not (List.isEmpty terms) ->
            let allNonneg, anyPos =
                terms
                |> List.fold
                    (fun (nn, pos) term ->
                        let termPos = strictSignIn ctx term = Some InEquality.Positive
                        nn && (termPos || classifyRealIn ctx term = NumberProperties.Expression.NonNegativeReal),
                        pos || termPos)
                    (true, false)
            if allNonneg && anyPos then Some InEquality.Positive
            else
                let allNonpos, anyNeg =
                    terms
                    |> List.fold
                        (fun (np, neg) term ->
                            let termNeg = strictSignIn ctx term = Some InEquality.Negative
                            np && (termNeg || classifyRealIn ctx (-term) = NumberProperties.Expression.NonNegativeReal),
                            neg || termNeg)
                        (true, false)
                if allNonpos && anyNeg then Some InEquality.Negative
                else None
        | _ -> None

and private isNotEqualNumber ctx expr (target: BigRational) =
    let literalUnequal =
        match expr with
        | Number v -> v <> target
        | Approximation(Approximation.Real f) -> System.Double.IsFinite f && f <> float target
        | Approximation(Approximation.Complex c) ->
            System.Double.IsFinite c.Real
            && System.Double.IsFinite c.Imaginary
            && (c.Imaginary <> 0.0 || c.Real <> float target)
        | Constant Constant.E | Constant Constant.Pi | Constant Constant.I -> true
        | _ -> false
    let intervalExcludes () =
        match ctx.Parsed.Intervals.TryFind expr with
        | Some interval ->
            let above =
                match interval.Lower with
                | Some(boundary, Number value) ->
                    value > target || (value = target && boundary = InEquality.Open)
                | _ -> false
            let below =
                match interval.Upper with
                | Some(boundary, Number value) ->
                    value < target || (value = target && boundary = InEquality.Open)
                | _ -> false
            above || below
        | None -> false
    literalUnequal
    || intervalExcludes ()
    || ctx.Parsed.NotEquals.Contains(expr, Expression.FromRational target)
    || (target = 0N
        && (strictSignIn ctx expr |> Option.isSome
            || match expr with
               | Product factors -> List.forall (fun factor -> isNotEqualNumber ctx factor 0N) factors
               | _ -> false))

let private isStrictlyPositiveIn ctx expr =
    strictSignIn ctx expr = Some InEquality.Positive

let private isNonzeroIn ctx expr = isNotEqualNumber ctx expr 0N
let private isNotOneIn ctx expr = isNotEqualNumber ctx expr 1N

let private isNotNegOneIn ctx n =
    isNotEqualNumber ctx n -1N || isNonzeroIn ctx (Expression.simplify (n + 1Q))

let private tryLinearSlope ctx x expr =
    match tryAffine x expr with
    | Some(m, _) when m <> 0Q && isNonzeroIn ctx m -> Some m
    | _ -> None

let private realLog ctx isRealU arg =
    if not isRealU || isStrictlyPositiveIn ctx arg then Function(Ln, arg)
    else Function(Ln, abs arg)

let private reciprocalFunction = function
    | Cos -> Some Sec
    | Sec -> Some Cos
    | Sin -> Some Csc
    | Csc -> Some Sin
    | Tan -> Some Cot
    | Cot -> Some Tan
    | Cosh -> Some Sech
    | Sech -> Some Cosh
    | Sinh -> Some Csch
    | Csch -> Some Sinh
    | Tanh -> Some Coth
    | Coth -> Some Tanh
    | _ -> None

let private tryUnaryPrimitive ctx isRealU fn u =
    match fn with
    | Exp -> Some(Function(Exp, u))
    | Ln -> Some(u * Function(Ln, u) - u)
    | Log -> Some(u * Function(Log, u) - u / ln 10Q)
    | Sin -> Some(-Function(Cos, u))
    | Cos -> Some(Function(Sin, u))
    | Tan -> Some(-(realLog ctx isRealU (Function(Cos, u))))
    | Cot -> Some(realLog ctx isRealU (Function(Sin, u)))
    | Sec -> Some(realLog ctx isRealU (Function(Sec, u) + Function(Tan, u)))
    | Csc -> Some(-(realLog ctx isRealU (Function(Csc, u) + Function(Cot, u))))
    | Sinh -> Some(Function(Cosh, u))
    | Cosh -> Some(Function(Sinh, u))
    | Tanh -> Some(Function(Ln, Function(Cosh, u)))
    | Coth -> Some(realLog ctx isRealU (Function(Sinh, u)))
    | Sech -> Some(Function(Atan, Function(Sinh, u)))
    | Csch -> Some(realLog ctx isRealU (Function(Tanh, u / 2Q)))
    | Asin -> Some(u * Function(Asin, u) + sqrt (1Q - u ** 2Q))
    | Acos -> Some(u * Function(Acos, u) - sqrt (1Q - u ** 2Q))
    | Atan -> Some(u * Function(Atan, u) - Function(Ln, 1Q + u ** 2Q) / 2Q)
    | Acot -> Some(u * Function(Acot, u) + Function(Ln, 1Q + u ** 2Q) / 2Q)
    | Asec when isRealU -> Some(u * Function(Asec, u) - Function(Ln, abs u + sqrt (u ** 2Q - 1Q)))
    | Acsc when isRealU -> Some(u * Function(Acsc, u) + Function(Ln, abs u + sqrt (u ** 2Q - 1Q)))
    | _ -> None

let private trySquaredPrimitive fn u =
    match fn with
    | Sec -> Some(Function(Tan, u))
    | Csc -> Some(-Function(Cot, u))
    | Sin -> Some(u / 2Q - Function(Sin, 2Q * u) / 4Q)
    | Cos -> Some(u / 2Q + Function(Sin, 2Q * u) / 4Q)
    | Tan -> Some(Function(Tan, u) - u)
    | Cot -> Some(-Function(Cot, u) - u)
    | Sech -> Some(Function(Tanh, u))
    | Csch -> Some(-Function(Coth, u))
    | _ -> None

type private QuadraticForm =
    { SignU: InEquality.StrictSign
      SignC: InEquality.StrictSign
      ScaleQ: Expression
      BaseV: Expression
      SlopeV: Expression
      MagC: Expression
      RootA: Expression }

let private simplifyPosSqrt ctx mag =
    Expression.simplifyWithAssumptions ctx.Assumptions (sqrt mag)

let private tryQuadraticForm ctx x expr =
    match expr with
    | Sum terms ->
        let xTerms, constTerms = List.partition (containsVar x) terms
        match xTerms, constTerms with
        | [ xTerm ], _ :: _ ->
            match Algebraic.separateFactors x xTerm with
            | kU, Power(v, Number two) when two = 2N ->
                match tryLinearSlope ctx x v with
                | Some mV ->
                    let c = Expression.simplifyWithAssumptions ctx.Assumptions (List.sum constTerms)
                    if containsVar x c then None
                    else
                        match strictSignIn ctx kU, strictSignIn ctx c with
                        | Some signU, Some signC ->
                            let magU = if signU = InEquality.Positive then kU else -kU
                            let magC = if signC = InEquality.Positive then c else -c
                            Some
                                { SignU = signU
                                  SignC = signC
                                  ScaleQ = simplifyPosSqrt ctx magU
                                  BaseV = v
                                  SlopeV = mV
                                  MagC = magC
                                  RootA = simplifyPosSqrt ctx magC }
                        | _ -> None
                | None -> None
            | _ -> None
        | _ -> None
    | _ -> None

let private tryQuadraticPrimitive ctx x radicand exponent =
    match tryQuadraticForm ctx x radicand with
    | None -> None
    | Some q ->
        let u = q.ScaleQ * q.BaseV
        let m = q.ScaleQ * q.SlopeV
        let a = q.RootA
        let isRealU = isRealIn ctx q.BaseV
        match q.SignU, q.SignC, exponent with
        | InEquality.Positive, InEquality.Positive, n when n = -1N ->
            Some(Function(Atan, u / a) / (m * a))
        | InEquality.Negative, InEquality.Negative, n when n = -1N ->
            Some(-(Function(Atan, u / a) / (m * a)))
        | InEquality.Negative, InEquality.Positive, n when n = -1N ->
            Some(realLog ctx isRealU ((a + u) / (a - u)) / (2Q * m * a))
        | InEquality.Positive, InEquality.Negative, n when n = -1N ->
            Some(realLog ctx isRealU ((u - a) / (u + a)) / (2Q * m * a))
        | InEquality.Negative, InEquality.Positive, n when n = -1N / 2N ->
            Some(Function(Asin, u / a) / m)
        | InEquality.Positive, InEquality.Positive, n when n = -1N / 2N ->
            Some(Function(Ln, u + sqrt radicand) / m)
        | InEquality.Positive, InEquality.Negative, n when n = -1N / 2N ->
            Some(realLog ctx isRealU (u + sqrt radicand) / m)
        | InEquality.Negative, InEquality.Positive, n when n = 1N / 2N ->
            Some((u * sqrt radicand + q.MagC * Function(Asin, u / a)) / (2Q * m))
        | InEquality.Positive, InEquality.Positive, n when n = 1N / 2N ->
            Some((u * sqrt radicand + q.MagC * Function(Ln, u + sqrt radicand)) / (2Q * m))
        | InEquality.Positive, InEquality.Negative, n when n = 1N / 2N ->
            Some((u * sqrt radicand - q.MagC * realLog ctx isRealU (u + sqrt radicand)) / (2Q * m))
        | _ -> None

let private tryTrigFactor = function
    | Function(fn, u) -> Some(fn, 1, u)
    | Power(Function(fn, u), Number n) when n = -1N -> Some(fn, -1, u)
    | Power(Function(fn, u), Number n) when n = -2N -> Some(fn, -2, u)
    | _ -> None

let private trigFactorParitySign fn power =
    if power = -2 then Some 1Q
    else
        match fn with
        | Cos | Sec | Cosh | Sech -> Some 1Q
        | Sin | Csc | Tan | Cot | Sinh | Csch | Tanh | Coth -> Some -1Q
        | _ -> None

let private tryTrigProduct ctx x f1 f2 =
    match tryTrigFactor f1, tryTrigFactor f2 with
    | Some(fn1, p1, u1), Some(fn2, p2, u2) ->
        let alignedSign =
            if u1 = u2 then Some 1Q
            elif Expression.simplify (u1 + u2) = 0Q then trigFactorParitySign fn2 p2
            else None
        alignedSign
        |> Option.bind (fun paritySign ->
            let matchOrdered a b =
                match a, b with
                | (Sec, 1), (Tan, 1)
                | (Tan, 1), (Cos, -1)
                | (Sin, 1), (Cos, -2) -> Some(fun u -> Function(Sec, u))
                | (Csc, 1), (Cot, 1)
                | (Cot, 1), (Sin, -1)
                | (Cos, 1), (Sin, -2) -> Some(fun u -> -Function(Csc, u))
                | (Sech, 1), (Tanh, 1)
                | (Tanh, 1), (Cosh, -1)
                | (Sinh, 1), (Cosh, -2) -> Some(fun u -> -Function(Sech, u))
                | (Csch, 1), (Coth, 1)
                | (Coth, 1), (Sinh, -1)
                | (Cosh, 1), (Sinh, -2) -> Some(fun u -> -Function(Csch, u))
                | (Sin, 1), (Cos, -1) -> Some(fun u -> -(realLog ctx (isRealIn ctx u) (Function(Cos, u))))
                | (Cos, 1), (Sin, -1) -> Some(fun u -> realLog ctx (isRealIn ctx u) (Function(Sin, u)))
                | (Sinh, 1), (Cosh, -1) -> Some(fun u -> Function(Ln, Function(Cosh, u)))
                | (Cosh, 1), (Sinh, -1) -> Some(fun u -> realLog ctx (isRealIn ctx u) (Function(Sinh, u)))
                | _ -> None
            matchOrdered (fn1, p1) (fn2, p2)
            |> Option.orElseWith (fun () -> matchOrdered (fn2, p2) (fn1, p1))
            |> Option.bind (fun build ->
                tryLinearSlope ctx x u1 |> Option.map (fun m -> paritySign * build u1 / m)))
    | _ -> None

let private tryAsecProduct ctx x f1 f2 =
    let matchPair a b =
        match a, b with
        | Power(v1, Number neg1), Power(radicand, Number negHalf) when neg1 = -1N && negHalf = -1N / 2N ->
            match tryQuadraticForm ctx x radicand with
            | Some q when q.SignU = InEquality.Positive
                          && q.SignC = InEquality.Negative
                          && isRealIn ctx q.BaseV ->
                if v1 = q.BaseV then
                    Some(Function(Asec, q.ScaleQ * abs q.BaseV / q.RootA) / (q.SlopeV * q.RootA))
                elif Expression.simplify (v1 + q.BaseV) = 0Q then
                    Some(-(Function(Asec, q.ScaleQ * abs q.BaseV / q.RootA) / (q.SlopeV * q.RootA)))
                else None
            | _ -> None
        | _ -> None
    matchPair f1 f2 |> Option.orElseWith (fun () -> matchPair f2 f1)

let private tryTableProduct ctx x = function
    | Product [ f1; f2 ] ->
        tryTrigProduct ctx x f1 f2
        |> Option.orElseWith (fun () -> tryAsecProduct ctx x f1 f2)
    | _ -> None

let internal integrateSimplePartialWithAssumptions assumptions x f =
    let ctx = buildContext assumptions
    let integrated, held = IntegrationResult.integrated, IntegrationResult.held
    let (|QuadraticTable|_|) = function
        | Power(Sum _ as radicand, Number n) when n = -1N || n = -1N / 2N || n = 1N / 2N ->
            tryQuadraticPrimitive ctx x radicand n
        | _ -> None
    let (|ReciprocalOrSquareTable|_|) = function
        | Power(Function(fn, u), Number n) when n = -1N ->
            reciprocalFunction fn
            |> Option.bind (fun r ->
                tryLinearSlope ctx x u
                |> Option.bind (fun m ->
                    tryUnaryPrimitive ctx (isRealIn ctx u) r u
                    |> Option.map (fun prim -> prim / m)))
        | Power(Function(fn, u), Number n) when n = 2N || n = -2N ->
            (if n = 2N then Some fn else reciprocalFunction fn)
            |> Option.bind (fun tf ->
                tryLinearSlope ctx x u
                |> Option.bind (fun m ->
                    trySquaredPrimitive tf u
                    |> Option.map (fun prim -> prim / m)))
        | _ -> None
    let rec iter =
        function
        | f when not (containsVar x f) -> integrated (f * x)
        | Identifier(Symbol _) as vx when vx = x -> integrated (vx ** 2 / 2)
        | Power(e, n) as p when not (containsVar x e) && containsVar x n ->
            match tryLinearSlope ctx x n with
            | Some m when isStrictlyPositiveIn ctx e && isNotOneIn ctx e ->
                integrated (p / (m * ln e))
            | _ -> held p
        | ReciprocalOrSquareTable prim -> integrated prim
        | QuadraticTable prim -> integrated prim
        | Power(e, n) when not (containsVar x n) ->
            match tryLinearSlope ctx x e with
            | Some m ->
                let isRealU = isRealIn ctx e
                if n = -1Q then
                    integrated (realLog ctx isRealU e / m)
                elif isNotNegOneIn ctx n then
                    integrated (integratePolynomExpr m n e)
                else
                    integrated (cases [ when_ (n ==. -1Q) (realLog ctx isRealU e / m)
                                        otherwise (integratePolynomExpr m n e) ])
            | None ->
                // Expansion leaves the power unchanged for a symbolic exponent or beyond its size cap,
                // and integrating that power again would not terminate.
                let poly = Power(e, n)
                if Polynomial.isPolynomial x e && n <> -1Q then
                    match Algebraic.expand poly with
                    | expanded when expanded = poly -> held poly
                    | expanded -> iter expanded
                else
                    held poly
        | Function(fn, u) as f ->
            match tryLinearSlope ctx x u with
            | Some m ->
                match tryUnaryPrimitive ctx (isRealIn ctx u) fn u with
                | Some prim -> integrated (prim / m)
                | None -> held f
            | None -> held f
        | Sum l -> IntegrationResult.sum (List.map iter l)
        | Product _ as e ->
            let k, e' = Algebraic.separateFactors x e
            if e' = e then
                match tryTableProduct ctx x e' with
                | Some prim -> integrated prim
                | None -> held e
            elif k = 1Q then
                iter e'
            else
                IntegrationResult.scale k (iter e')
        | f -> held f
    iter f

let internal integrateSimplePartial x f = integrateSimplePartialWithAssumptions [] x f

let internal freshConstant varname e =
    let vs = Expression.findVariables e
    let varname = defaultArg varname "C"
    let var = symbol varname
    let cvs =
        vs
        |> Seq.filter (function
            | ExpressionPatterns.IsSymbolVar s -> s.Contains varname
            | _ -> false)

    let i = Seq.length cvs
    var[(i + 1)]

let private integratePartialResAuxWithAssumptions assumptions varname trackConstants x e =
    match integrateSimplePartialWithAssumptions assumptions x e with
    | { Finished = s; Residuals = [] } ->
        (if not trackConstants then s else s + freshConstant varname s), true
    | r -> IntegrationResult.toExpression x r, false

let integratePartialResAux varname trackConstants x e =
    integratePartialResAuxWithAssumptions [] varname trackConstants x e

let integratePartialResWithAssumptions assumptions x e =
    integratePartialResAuxWithAssumptions assumptions None false x e

let integratePartialWithAssumptions assumptions x e =
    fst (integratePartialResWithAssumptions assumptions x e)

let evalIntegralWithAssumptions assumptions =
    function
    | IsIntegral(f, dx) -> integratePartialWithAssumptions assumptions dx f
    | f -> f

let integratePartialRes x e = integratePartialResWithAssumptions [] x e

let integratePartial x e = fst (integratePartialRes x e)

let evalIntegral = evalIntegralWithAssumptions []

let evalIntegralC_vname varname =
    function
    | IsIntegral(f, dx) -> fst (integratePartialResAux varname true dx f)
    | f -> f

let evalIntegralC = evalIntegralC_vname None

/// The integrand is continuous for every real x: it is built from x and constants free of x
/// with sums, products, powers with a non-negative integer exponent, a positive number raised
/// to a passing exponent, and sin, cos and exp of passing arguments.
let rec private continuousEverywhere x f =
    let passes = continuousEverywhere x
    match f with
    | _ when not (containsVar x f) -> true
    | Identifier _ -> true
    | Sum terms | Product terms -> List.forall passes terms
    | Power(b, Number n) when n.IsInteger && n >= 0N -> passes b
    | Power(Number r, p) when r > 0N -> passes p
    | Function((Sin | Cos | Exp), arg) -> passes arg
    | _ -> false

/// Every divisor the integrator introduces is a nonzero number. In each summand of the expanded
/// integrand, the factors that depend on x are built from x and rational numbers only, so a
/// coefficient the integrator extracts from them is rational, and a zero coefficient would
/// already have removed x from the term. Inside those factors, every subexpression free of x
/// must be a number, so the closed coefficient sin(1) in exp(sin(1)*x) fails the check. A number
/// raised to a power of x must not be 1, so its logarithm, the other divisor, is nonzero. The
/// factor free of x, such as a in a*x, is multiplied back after integration and is never a divisor.
let private rationalDivisors x f =
    let rec rational e =
        match e with
        | Number _ -> true
        | _ when not (containsVar x e) -> false
        | Identifier _ -> true
        | Sum terms | Product terms -> List.forall rational terms
        | Power(Number r, p) -> r <> 1N && rational p
        | Power(b, p) -> rational b && rational p
        | Function(_, arg) -> rational arg
        | _ -> false
    Algebraic.expand f
    |> Algebraic.summands
    |> List.forall (Algebraic.separateFactors x >> snd >> rational)

/// The antiderivative's difference at the bounds when the fundamental theorem applies: finite
/// bounds, an integrand continuous everywhere and divisors that are nonzero numbers. Any other
/// definite integral stays held.
let evalDefiniteIntegral =
    function
    | IsDefiniteIntegral(f, dx, a, b) as fn
        when not (isInfinity a || isInfinity b) && continuousEverywhere dx f && rationalDivisors dx f ->
        match integratePartialRes dx f with
        | (_, false) -> fn
        | (e, true) -> Expression.replaceWith (konst b) dx e - Expression.replaceWith (konst a) dx e
    | f -> f
 
let evalDefiniteIntegralUsing integrator = function
    | IsDefiniteIntegral(f, dx,a,b) as fn ->
        match integrator f with
            | IsIntegral _ -> fn
            | e -> Expression.replaceWith (konst b) dx e - Expression.replaceWith (konst a) dx e
    | f -> f
    
let rec integrateByParts2 order expr = 
    let doIntegrateByParts dx a b =
        let u = a 
        let du = D dx u 
        let dv = b 
        let v = evalIntegral (integral dx dv) 
        u * v - evalIntegral (integral dx (v * du))
    match expr with
    | IsIntegral(Product [a;b],dx) -> 
        if order = 1 then doIntegrateByParts dx a b else doIntegrateByParts dx b a
    | IsIntegral(f,dx) -> integrateByParts2 order (integral dx (Product [1Q; f]))
    | f -> f 

let rec integrateByParts expr = 
    let doIntegrateByParts prev dx a b =
        let u = a 
        let du = D dx u 
        let dv = b 
        let v = evalIntegral (integral dx dv) 
        let res = u * v - evalIntegral (integral dx (v * du)) 
        if Structure.exists (Expression.isIntegral) res then
           match prev with 
           | None -> res, false
           | Some ex -> if Structure.width ex > Structure.width res then res, false else ex,false
        else res, true
    match expr with
    | IsIntegral(Product [a;b],dx) -> 
        let res, ok = doIntegrateByParts None dx a b
        if ok then res
        else doIntegrateByParts (Some res) dx b a |> fst
    | IsIntegral(f,dx) -> integrateByParts (integral dx (Product [1Q; f]))
    | f -> f  

  
let uSubstitution expr =
    let usub = symbol "u_{sub}"

    let substitute n y (f : FuncType) =
        let f' = f.WrapExpression usub
        match integratePartialRes usub f' with
        | res, true -> n * replaceSymbolWith y usub res
        | f, false -> f 
    let inner dx innerExpr =
        match innerExpr with
        | Product [ AsFunction(f1, y1) as x1; AsFunction(f2, y2) as x2 ] ->
            match x2 / (D dx y1) with
            | Number _ as n -> substitute n y1 f1
            | _ ->
                match x1 / (D dx y2) with
                | Number _ as n -> substitute n y2 f2
                | _ -> integral dx innerExpr
        | _ -> integral dx innerExpr

    match expr with
    | IsIntegral(f, dx) -> inner dx f
    | Product [ IsIntegral(f, dx); a ] 
    | Product [ a; IsIntegral(f, dx) ] -> a * inner dx f
    | f -> f
  
let uSubstitutionSteps expr =
    let usub = symbol "u_{sub}"
    let trace = StepTrace(sprintf "$%s$" (Expression.toFormattedString expr))
    let failtrace = StepTrace(sprintf "$%s$" (Expression.toFormattedString expr))
    let substitute n y (f : FuncType) =
        let f' = f.WrapExpression usub
        match integratePartialRes usub f' with
        | res, true ->  
            trace.Add("And: ${0}$", [integral usub f' <=> res])
            n * replaceSymbolWith y usub res, trace
        | res, false ->  
            failtrace.Add(integral usub f' <=> res)
            res, failtrace

    let inner dx innerExpr =
        match innerExpr with
        | Product [ AsFunction(f1, y1) as x1; AsFunction(f2, y2) as x2 ] ->
            failtrace.Add ("${0}$ is not proportional to ${1}={2}$",fmt, 
                            [x2; diff dx y1;D dx y1])
            match x2 / (D dx y1) with
            | Number _ as n ->
                trace.Add
                  ("${0}$. Therefore ${1}$ and ${2} \\propto {3}$",
                    [|  usub <=> y1 |> string;
                        diff dx usub <=> D dx y1 |> string;
                        fmt (D dx y1) ;
                        fmt x2|])  
                sprintf "Allowing rewrite: $%sd%s = %sd%s$" (fmt n)
                    (fmt usub)
                    (fmt ((D dx y1) * n))
                    (fmt dx) |> trace.Add  
                trace.Add("Container function: " + string f1) 
                substitute n y1 f1
            | _ ->
                failtrace.Add ("${0}$ is not proportional to ${1}={2}$", fmt, 
                                [x1; diff dx y2; D dx y2])
                match x1 / (D dx y2) with
                | Number _ as n ->
                    trace.Add
                     ("${0}$. Therefore ${1}$ and ${2} \\propto {3}$",
                     [| usub <=> y2 |> string
                        diff dx usub <=> D dx y2 |> string
                        fmt (D dx y2) 
                        fmt x1|])  
                    sprintf "Allowing rewrite: $%sd%s = %sd%s$" (fmt n)
                        (fmt usub)
                        (fmt ((D dx y2) * n))
                        (fmt dx) |> trace.Add 
                    trace.Add("Container function: " + string f2)
                    substitute n y2 f2
                | _ -> integral dx innerExpr, failtrace
        | _ -> integral dx innerExpr, failtrace

    match expr with
    | IsIntegral(f, dx) -> inner dx f
    | Product [ IsIntegral(f, dx); a ] | Product [ a; IsIntegral(f, dx) ] ->
        let r, tr = inner dx f in a * r, tr
    | f -> f, failtrace


module Integral =
    let inner = function IsIntegral(f,_) | IsDefiniteIntegral(f,_,_,_) -> f | f -> f
    
    let integratingVar = function 
        | IsIntegral(_,dx) 
        | IsDefiniteIntegral(_,dx,_,_) -> Some dx 
        | _ -> None
        
    let toDefinite a b = function
        | IsIntegral (f, dx) -> defintegral dx a b f
        | f -> f
        
    /// <summary>
    /// Given an integral expression, rewrites it as sums.
    /// </summary>
    /// <param name="usedelta">If true, uses delta notation for the discretized variable of integration.</param>
    /// <param name="expr">The integral expression to rewrite.</param>
    /// <returns>The rewritten expression.</returns>
    let rewriteAsSum usedelta expr = 
        let dxtodelta dx = 
            let delta = if Utils.InfixFormat = "Infix" then "Δ" else "\\Delta "
            V(delta + symbolString dx)
        let rec inner = function
            | IsIntegral((IsIntegral _ as innerexpr), dx) -> 
                let innerexpr' = inner innerexpr   
                FunctionN(SumOver, [Product[yield innerexpr'; if usedelta then yield dxtodelta dx]; dx])

            | IsIntegral(x, dx) -> 
                FunctionN(SumOver, [Product[yield x; if usedelta then yield dxtodelta dx] |> Expression.simplifyLite ; dx])

            | IsDefiniteIntegral((IsIntegral _ as innerexpr), dx, a, b) ->
                let innerexpr' = inner innerexpr   
                FunctionN(SumOver, [Product[yield innerexpr'; if usedelta then yield dxtodelta dx]; dx; a; b])

            | IsDefiniteIntegral(x, dx, a, b) ->
                FunctionN(SumOver, [Product[yield x; if usedelta then yield dxtodelta dx] |> Expression.simplifyLite ; dx; a; b])

            | f -> f
        inner expr          
                       
    let rewriteAsExpectation =
        function
        | FunctionN(Integral, Product l :: _) as f ->
            maybe {
                let! p =
                    List.tryFind (function
                    | FunctionN(Probability, _) -> true
                    | _ -> false) l

                return FunctionN(Expectation, [ (Product l) / p; p ])
            }
            |> Option.defaultValue f
        | f -> f
     
    let ofExpectation = function
        | FunctionN(Expectation, [ expr; distr ]) as ex ->
            //need to handle nesting
            let dxs = Prob.getVariable distr
            //dxs is either a tuple or a single variable
            match dxs with
            | Some (Tupled (v::vars)) -> 
                vars 
                |> List.fold (fun expr dx -> integral dx expr) (integral v (distr * expr))
            | Some (Identifier _ as dx) -> integral dx (distr * expr)
            | _ -> ex 
        | f -> f    
         
    let rewriteGammaAsIntegral = function 
        | Function(Gamma, z) ->  
            defintegral t 0 Symbolics.Operators.infinity ((t**(z-1.)) * exp(-t))
        | x -> x

    let cancelDerivative = function
    | IsIntegral(IsDerivative(_, f, dx), dx') when dx = dx' -> f
    | x -> x

    let makeDefinite a b = function
        | IsIntegral(f, dx) -> defintegral dx a b f
        | f -> f

    let ofDefinite = function
        | IsDefiniteIntegral(f, dx, _, _) -> integral dx f
        | f -> f

    ///<summary>Computes the relative entropy or KL divergence between two probability distributions. D(p||q) = \int p(x) log(p(x)/q(x)) dx</summary>
    /// <param name="px">The first probability distribution</param>
    /// <param name="qx">The second probability distribution</param>
    /// <returns>The relative entropy between the two distributions</returns>
    let relativeEntropy px qx =
        //KL divergace D(p||q) = \int p(x) log(p(x)/q(x)) dx
        let calc px qx =
            //we need to integrate over all variables in px
            match Prob.getVariable px with
            | Some(Tupled(v :: vs)) -> 
                //we also need to marginalize over all variables in qx
                let qxvars =    
                    match Prob.getVariable qx with 
                    | Some (Tupled vs) -> vs
                    | Some v -> [v]
                    | None -> []
                //remove all variables in px from qx
                let qxvars = 
                    let pxset = Hashset (v::vs)
                    qxvars |> List.filter (pxset.Contains >> not)

                vs @ qxvars
                |> List.fold (flip integral) (integral v (px * log (px / qx)))
            | Some v -> integral v (px * log (px / qx))
            | None -> undefined
        match px, qx with
        | IsProb _ as px, (IsProb _ as qx) -> 
            calc px qx
        | px, (Product l as qx) when List.forall Prob.isProb l -> 
            calc px qx
        | (Product l as px), qx when List.forall Prob.isProb l -> 
            calc px qx 
        | _ -> undefined

    let rewriteAsKLDivergence = function
        | (IsExpectation(IsLogRatio(px, qx), p) as f) when p = px -> define (klDivergence px qx) f
        | IsIntegral(IsRelativeEntropyTerm(px, qx), _) as f -> define (klDivergence px qx) f
        | f -> f

    ///<summary>
    /// Computes the mutual information between X and Y. I(X;Y) = \int \int p(x,y) log(p(x,y)/(p(x)p(y))) dx dy
    /// </summary>
    /// <param name="px">The marginal distribution of X</param>
    /// <param name="py">The marginal distribution of Y</param>
    /// <param name="pxy">The joint distribution of X and Y</param>
    /// <returns>The mutual information between X and Y</returns>
    let mutualInformation px py pxy =
        //I(X;Y) = \int \int p(x,y) log(p(x,y)/(p(x)p(y))) dx dy
        //It is also the KL divergence between the joint distribution and the product of the marginals
        relativeEntropy pxy (px * py)

    ///<summary>
    /// Computes the (discrete) conditional entropy of Y given X. H(Y|X) = \sum_x \sum_y p(x,y) log(p(x,y)/p(x))
    /// </summary>
    /// <param name="px">The marginal distribution of X</param>
    /// <param name="py">The marginal distribution of Y</param>
    /// <returns>The conditional entropy of Y given X</returns>
    let conditionalEntropy cpyx = 
        //P(X|Y) = P(X,Y)/P(Y)
        //H(Y|X) = \sum_x \sum_y p(x,y) log(p(x,y)/p(x)) 
        match cpyx with
        | IsCondProb _ ->
            let jpy = Prob.condToJoint p   
            match Prob.getVariable cpyx with
            | Some(Tupled(v :: vs)) ->    
                vs  
                |> List.fold (fun sums varx -> Summations.Σ(varx, sums)) (Summations.Σ(v, Rational.numerator jpy * log jpy))
            | Some v -> Summations.Σ(v, Rational.numerator jpy * log jpy)
            | None -> undefined   
        | _ -> undefined
 
    let entropy p = 
        //H(X) = -\sum_x p(x) log(p(x))
        match p with
        | IsProb _ as p -> 
            match Prob.getVariable p with
            | Some(Tupled(v :: vs)) ->  
                vs
                |> List.fold (fun sums varx -> Summations.Σ(varx, sums)) (Summations.Σ(v, p * log p))
            | Some v -> Summations.Σ(v, p * log p)
            | None -> undefined   
        | _ -> undefined

module DefiniteIntegral = 
    let makeInDefinite = function
        | IsDefiniteIntegral(f, dx, _, _) -> integral dx f
        | f -> f

module Riemann =
    let ofIntegral = function 
        | IsDefiniteIntegral (f,dx,a,b) -> 
            let deltax = (b - a) / n
            let x_i = a + deltax * i

            summation i 1Q n (deltax * Expression.replaceWith (konst x_i) dx f)
            |> limit n Symbolics.Operators.infinity 
        | _ -> undefined
         

module Units =
    open Units
    let integrate (dx:Units) (fx : Units) =
        Units.Create (evalIntegral (integral dx.Quantity fx.Quantity), fx.Unit * dx.Unit, Units.ComposeBases(UnitDisplayBasis.mul, fx, dx))

    let definiteIntegrate a b (dx:Units) (fx : Units) =
        Units.Create (evalDefiniteIntegral (defintegral dx.Quantity a b fx.Quantity), fx.Unit * dx.Unit, Units.ComposeBases(UnitDisplayBasis.mul, fx, dx))

    type Units with
        static member Integrate(differential:Units,fn : Units) =
            integrate differential fn

        static member DefiniteIntegrate(start, stop, differential:Units, fn : Units) =
            definiteIntegrate start stop differential fn
