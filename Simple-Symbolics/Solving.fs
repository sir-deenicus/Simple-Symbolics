module MathNet.Symbolics.Solving

open MathNet.Symbolics
open Core
open Vars
open Prelude.Common
open Utils
open MathNet.Symbolics.NumberProperties
open Units
open Equations
open MathNet.Symbolics.Operators
open System
open MathNet.Numerics.RootFinding

let quadraticSolve x p =
    if Polynomial.isPolynomial x p && Polynomial.degree x p = 2Q then
        let coeffs = Polynomial.coefficients x p
        let a, b, c = coeffs.[2], coeffs.[1], coeffs.[0]

        Expression.simplify ((-b + sqrt (b ** 2 - 4 * a * c)) / (2 * a)),
        Expression.simplify ((-b - sqrt (b ** 2 - 4 * a * c)) / (2 * a))
    else
        undefined, undefined

let completeSquare x p =
    if Polynomial.isPolynomial x p && Polynomial.degree x p = 2Q then
        let coeffs = Polynomial.coefficients x p
        let a, b, c = coeffs.[2], coeffs.[1], coeffs.[0]
        a * (x + b / (2 * a)) ** 2 + c - b ** 2 / (4 * a)
    else
        p

let cubicSolve (coeffs: Expression[]) =
    let coeffs =
        [| for c in coeffs do
               match Expression.toFloat c with
               | Some c -> c
               | None -> () |]

    let a = coeffs[3]
    let b = coeffs[2]
    let c = coeffs[1]
    let d = coeffs[0]

    let struct (r1, r2, r3) = MathNet.Numerics.FindRoots.Cubic(d, c, b, a)
    [| r1; r2; r3 |] |> Array.map Complex.ofNumericsComplex

let cubicSolveSymbolic (coeffs: Expression[]) =
    let a = coeffs[3]
    let b = coeffs[2]
    let c = coeffs[1]
    let d = coeffs[0]

    let b = b / a
    let c = c / a
    let d = d / a
    let q = (3Q * c - b ** 2Q) / 9Q
    let r = (9Q * b * c - 27Q * d - 2Q * b ** 3Q) / 54Q
    let disc = q ** 3Q + r ** 2Q
    let t1 = b / 3Q

    match Expression.toFloat disc with
    | None -> [||]
    | Some discf ->
        if discf > 0.0 then
            let temp = 1Q / 3Q 

            let s = r + sqrt disc
            match Expression.toFloat s with
            | Some sf ->
                let s' = if sf < 0.0 then -((-s) ** temp) else s ** temp
                let t = r - sqrt disc

                match Expression.toFloat t with
                | Some tf  ->
                    let t' = if tf < 0.0 then -((-t) ** temp) else t ** temp

                    [| Complex(-t1 + s' + t', 0Q)
                       Complex(-(t1 + ((s' + t') / 2Q)), sqrt (3Q) * (-t' + s') / 2Q)
                       Complex(-(t1 + ((s' + t') / 2Q)), - sqrt(3Q) * (-t' + s') / 2Q) |]
                | None -> [||]
            | None -> [||]
        elif discf = 0.0 then
            match Expression.toFloat r with
            | Some rf ->
                let rv =
                    if rf < 0.0 then
                        -((-r) ** (1Q / 3Q))
                    else
                        r ** (1Q / 3Q)

                [| Complex(-t1 + 2Q * rv, 0Q); Complex(-(rv + t1), 0Q) |]
            | None -> [||]
        else
            let d1 = arccos (r / sqrt ((-q)**3Q))
            let temp = 2Q * sqrt (-q)

            [| Complex(-t1 + temp * cos (d1 / 3Q), 0Q)
               Complex(-t1 + temp * cos ((d1 + 2Q * Math.PI) / 3Q), 0Q)
               Complex(-t1 + temp * cos ((d1 + 4Q * Math.PI) / 3Q), 0Q) |]

//https://stackoverflow.com/a/71012895
let quarticSolve (coeffs: Expression[]) =
    let inline cx r = Numerics.Complex(r, 0.)

    let coeffs =
        [| for c in coeffs do
               match Expression.toFloat c with
               | Some c -> c
               | None -> () |]

    if coeffs.Length <> 5 then
        [||]
    else
        let a = coeffs[4]
        let b = coeffs[3]
        let c = coeffs[2]
        let d = coeffs[1]
        let e = coeffs[0]

        let D0 = cx (c * c - 3.0 * b * d + 12.0 * a * e)

        let D1 =
            cx (
                2.0 * c * c * c - 9.0 * b * c * d + 27.0 * b * b * e + 27.0 * a * d * d
                - 72.0 * a * c * e
            )

        let p = cx ((8.0 * a * c - 3.0 * b * b) / (8.0 * a * a))
        let q = cx ((b * b * b - 4.0 * a * b * c + 8.0 * a * a * d) / (8.0 * a * a * a))

        let c1 = Numerics.Complex.Sqrt(D1 * D1 - 4.0 * D0 * D0 * D0)

        let Q = Numerics.Complex.Pow((D1 + c1) / cx 2.0, 1.0 / 3.0)

        let S = Numerics.Complex.Sqrt(-2.0 * p / 3.0 + (Q + D0 / Q) / (3.0 * a)) / 2.0
        let u = Numerics.Complex.Sqrt(-4.0 * S * S - 2.0 * p + q / S) / 2.0
        let v = Numerics.Complex.Sqrt(-4.0 * S * S - 2.0 * p - q / S) / 2.0
        let ba = cx (-b / (4.0 * a))
        let x1 = ba - S + u
        let x2 = ba - S - u
        let x3 = ba + S + v
        let x4 = ba + S - v
        [| x1; x2; x3; x4 |] |> Array.map Complex.ofNumericsComplex


module Polynomial =
    //Sometimes there might be rational coefficients. So multiply by denominators to get out integers.
    ///Returns Least Common multiple of denominator coefficients and polynomial with integer coefficients from multiplying by lcm
    let toIntegerCoefficients fx =
        let denominators =
            [ for c in Polynomial.coefficients x fx do
                  if not (Expression.isInteger c) then
                      yield Rational.denominator c ]

        if List.isEmpty denominators then
            1Q, fx
        else
            // get rid of denominators by multiplying by their least common multiple
            let lcm = Numbers.lcm denominators

            if lcm = undefined then
                1Q, fx
            else
                lcm, fx * lcm |> Algebraic.expand

    ///The rational roots method to factor polynomials with rational roots with degree > 2
    let factor x fx =
        //this will iterate
        let rec loop zeros fx =

            //Simple cases
            let deg = Polynomial.degree x fx

            if deg = 0Q then
                (fx, Operators.undefined) :: zeros
            elif deg = 1Q then
                let coeff = Polynomial.coefficient x 1 fx
                let constant = Polynomial.coefficient x 0 fx
                (fx, (-constant / coeff)) :: zeros
            elif deg = 2Q then
                let a, b = quadraticSolve x fx
                (x - a, a) :: (x - b, b) :: zeros
            else //Get all the Polynomial coefficients and their factors.
                let coeffs = Polynomial.coefficients x (toIntegerCoefficients fx |> snd)

                if Array.forall Expression.isInteger coeffs then //Ensure integer coefficients
                    let numfactors =
                        Array.collect (abs >> factorsExpr >> Option.defaultValue [] >> List.toArray) coeffs |> Hashset

                    //evaluate each candidate and its negation, collecting all inputs
                    //which evaluate to zero.
                    let pfactors =
                        [ for f in numfactors do
                              yield!
                                  [ for fval in [ f; -f ] do
                                        let eval = replaceSymbolWith fval x fx |> Expression.fullSimplify

                                        if eval = 0Q then
                                            yield x - fval, fval ] ]

                    match pfactors with
                    | [] -> zeros
                    | _ ->
                        //The factors can be multiplied such that dividing by them leaves
                        //us with a simpler polynomial.
                        let p = pfactors |> List.map fst |> List.reduce (*) |> Algebraic.expand
                        let fx', rem = Polynomial.divide x fx p

                        if rem <> 0Q then
                            failwith "Polynomial factoring unexpected error"

                        loop (pfactors @ zeros) fx'
                else
                    zeros

        let fs, zs = List.unzip (loop [] fx)

        (match fs with
         | [] -> None
         | _ -> Some(Product fs)),
        List.filter ((<>) Operators.undefined) zs

let internal reArrangeExprEquation previnstr prevops focusVar (left, right) =
     let rec iter fx instrs ops =
         match fx with
         | f when f = focusVar -> f, instrs, ops
         | Power(b, x) when containsVar focusVar x -> iter x ($"take log base {fmt b} of {fmt x}"::instrs) ((fun x -> log b x) :: ops)
         | Power(f, p) -> 
             iter f ($"take nth root of {fmt f} with n = {fmt p}" ::instrs) ((fun (x: Expression) -> x ** (1 / p)) :: ops)
         | Sum []
         | Sum [ _ ]
         | Product []
         | Product [ _ ] -> fx, instrs, ops
         | Product l ->

             let matched, novar = List.partition (containsVar focusVar) l

             let ops', instrs' =
                 match novar with
                 | [] -> ops, instrs 
                 | _ -> (fun x -> x / (Product novar)) :: ops, $"divide {fmt fx} by {fmt (Product novar)}"::instrs

             match matched with
             | [] -> fx, instrs', ops'
             | [ h ] -> iter h instrs' ops'
             | hs -> Product hs, instrs', ops'
         | Sum l -> 

             let matched, novar = List.partition (containsVar focusVar) l

             let ops', instrs' =
                 match novar with
                 | [] -> ops, instrs 
                 | _ -> (fun x -> x - (Sum novar)) :: ops, $"subtract {fmt fx} by {fmt (Sum novar)}"::instrs

             match matched with
             | [] -> fx, instrs',ops'
             | [ h ] -> iter h instrs' ops'
             | hs -> Sum hs, instrs', ops'
         | FunctionN(Log, [ b; x ]) -> 
             iter x ($"exponentiate {fmt b} to the power of {fmt x}"::instrs) ((fun x -> b ** x) :: ops)

         | Function(Ln, x) -> 
             iter x ($"exponentiate e to the power of {fmt x}"::instrs) (exp :: ops)
         | Function(Exp, x) ->    
             iter x ($"apply log to {fmt x}"::instrs) (ln :: ops) 
         | Function(Tan, x) -> 
             iter x ("apply arctan"::instrs) ((fun x -> Function(Atan, x)) :: ops)
         | Function(Erf, x) ->

             iter x ("apply inverse error function"::instrs) ((fun x -> Function(ErfInv, x)) :: ops)
         | Function(Cos, x) ->  

             iter x ("apply arccos"::instrs) ((fun x -> Function(Acos, x)) :: ops)
         | Function(Sin, x) ->

             iter x ("apply arcsin"::instrs) ((fun x -> Function(Asin, x)) :: ops)
         | IsDerivative(_, f, dx) ->

             iter f ("integrate"::instrs) ((fun x -> integral dx x) :: ops)
         | IsIntegral(f, dx) -> 

             iter f ("differentiate"::instrs) ((fun x -> diff dx x) :: ops)         
         | IsMatrix m -> 

             iter m ("multiply left side by matrix inverse"::instrs) ((fun e -> inverse m * e) :: ops)
         | _ -> Undefined, instrs, ops //failwith "err"

     let f, instrs, ops = iter left previnstr prevops
     (f, ops |> List.rev |> List.fold (fun e f -> f e) right |> Expression.simplify), (instrs, ops, (left, right))

let reArrangeExprUnits silent focusVar (left, right) =
    let rec iter fx ops =
        match fx with
        | f when f = focusVar -> f, ops 
        | Pow(_, x) when UnitsExpr.containsVar focusVar x -> failwith "Not implemented"
        | Units.UnitsExpr.Mul(a,b) ->
            if not silent then
                printfn "divide"

            let matched, novar = List.partition (UnitsExpr.containsVar focusVar) [a;b]

            let ops' =
                match novar with
                | [] -> ops 
                | _ -> (fun x -> x / (UnitsExpr.product novar)) :: ops

            match matched with
            | [] -> fx, ops'
            | [ h ] -> iter h ops'
            | hs -> UnitsExpr.product hs, ops'

        | Add(a,b) -> 
            if not silent then
                printfn "subtract"

            let matched, novar = List.partition (UnitsExpr.containsVar focusVar) [a;b]

            let ops' =
                match novar with
                | [] -> ops 
                | _ -> (fun x -> x - (UnitsExpr.sum novar)) :: ops

            match matched with
            | [] -> fx, ops'
            | [ h ] -> iter h ops'
            | hs -> UnitsExpr.sum hs, ops' 

        | Const _ as expr ->  
            expr, (fun x -> x / expr) :: ops

        | Neg a ->
            let contains = UnitsExpr.containsVar focusVar a

            if contains then
                if not silent then
                    printfn "negate"

                iter a ((fun x -> x / Const -1) :: ops)
            else
                fx, ops

         | Pow(f, Const p) -> iter f ((fun x -> Pow(x, Const (1 / p))) :: ops)

    let f, ops = iter left []
    let res = ops |> List.rev |> List.fold (fun e f -> f e) right
    (f, res)  

let reArrangeEquation focusVar (e: Equation) =
     reArrangeExprEquation [] [] focusVar e.Definition |> fst |> Equation
      
let processOpsTrace annotate ops =
     let instrs, ops, (_, startexpr) = ops
     let ops' = Expression.simplify :: ops 

     if annotate then  
         let instrs' = List.map2 (fun s e -> TraceExplain.Instr (e, s)) ("simplify"::instrs) ops'  
         stepTracer true false fmt startexpr (List.rev instrs')
     else 
         stepTracer true false fmt startexpr (List.map TraceExplain.Op (List.rev ops'))

let processOpsTraceAsEquation annotate ops = 
    let instrs, ops, (left, right) = ops
    let ops' = (eqApp Expression.simplify) :: List.map eqApp ops

    if annotate then  
        let instrs' = List.map2 (fun s e -> TraceExplain.Instr (e, s)) ("simplify"::instrs) ops'  
        stepTracer true true string (left <=> right) (List.rev instrs')
    else
        stepTracer true true string (left <=> right) (List.map TraceExplain.Op (List.rev ops'))
  

let solveForWithTrace targetVar (eq: Equation) =
    let adjust (eq: Equation) = //move it left collect as polyonmial
        eq - eq.Right
        |> Equation.Apply Algebraic.expand
        |> Equation.ApplyToLeft(fun f ->
            if Polynomial.isPolynomial targetVar f then
                Polynomial.collectTerms targetVar f
            else f)
    //does the rhs have targetVar in it?
    let eq', adjusted =
        if containsVar targetVar eq.Right then
            adjust eq, true
        else eq, false
    let res, instrs = reArrangeExprEquation [] [] targetVar eq'.Definition
    match res with
    | Identifier _, r -> [ targetVar <=> r ], instrs
    | e ->
        let peq = if adjusted || eq'.Right = 0Q then eq' else adjust eq'

        if Polynomial.isPolynomial targetVar peq.Left then
            let vals =
                Polynomial.factor targetVar peq.Left
                |> snd
                |> List.map (fun e -> targetVar <=> e)

            match vals with
            | [] ->
                //is it cubic or quartic?
                match Polynomial.degree targetVar peq.Left with
                | IsIntegerLiteral 3 -> 
                    let res = cubicSolveSymbolic (Polynomial.coefficients targetVar peq.Left)

                    [ for r in res do
                        targetVar <=> Complex.toExpression (r.Simplify()) ], ([], [], (undefined, undefined))
                | IsIntegerLiteral 4 ->
                    let res = quarticSolve (Polynomial.coefficients targetVar peq.Left)

                    [ for r in res do
                          targetVar <=> Complex.toExpression (Complex.simplify r) ], ([], [], (undefined, undefined))  
                | _ -> [ Equation e ], instrs
            | es -> es, instrs
        else
            [ Equation e ], instrs


let solveFor targetVar (eq:Equation) = solveForWithTrace targetVar eq |> fst

let reArrangeInEquality focusVar (e: InEquality) =
    let simplify expr = Expression.simplify expr

    let requireDomain predicate message expression =
        if not (predicate e.Assumptions expression) then
            invalidArg "expression" message

    let rec removeMonotonicFunctions (current: InEquality) =
        let preserve left right =
            current.OfExpr(left, right)
            |> removeMonotonicFunctions

        match current.Left, current.Right with
        | Function(Exp, left), Function(Exp, right) ->
            preserve left right
        | Function(Ln, left), Function(Ln, right) ->
            requireDomain
                InEquality.isStrictlyPositive
                "The argument of ln must be known to be strictly positive."
                left

            requireDomain
                InEquality.isStrictlyPositive
                "The argument of ln must be known to be strictly positive."
                right

            preserve left right
        | SquareRoot left, SquareRoot right ->
            requireDomain
                InEquality.isNonnegative
                "The argument of sqrt must be known to be nonnegative."
                left

            requireDomain
                InEquality.isNonnegative
                "The argument of sqrt must be known to be nonnegative."
                right

            preserve left right
        | FunctionN(Log, [ leftBase; left ]),
          FunctionN(Log, [ rightBase; right ])
            when leftBase = rightBase ->
            requireDomain
                InEquality.isStrictlyPositive
                "The argument of log must be known to be strictly positive."
                left

            requireDomain
                InEquality.isStrictlyPositive
                "The argument of log must be known to be strictly positive."
                right

            match
                InEquality.logBaseIsIncreasing
                    current.Assumptions
                    leftBase
            with
            | Some true ->
                preserve left right
            | Some false ->
                current.OfExpr(
                    InEquality.flipComparer current.Comparer,
                    left,
                    right
                )
                |> removeMonotonicFunctions
            | None ->
                invalidArg
                    "baseExpression"
                    "The log base must be known to be greater than 1 or strictly between 0 and 1."
        | _ ->
            current

    let monotonicNormalized = removeMonotonicFunctions e

    let expressionTerms =
        function
        | Sum terms -> terms
        | expression -> [ expression ]

    let denominators =
        [ monotonicNormalized.Left; monotonicNormalized.Right ]
        |> List.collect expressionTerms
        |> List.map Rational.denominator
        |> List.filter (containsVar focusVar)
        |> List.distinct

    let normalized =
        match denominators with
        | [] ->
            monotonicNormalized
        | _ ->
            let multiplier =
                denominators
                |> List.fold (fun product denominator ->
                    product * denominator) 1Q
                |> simplify

            let comparer =
                InEquality.comparisonAfterScaling
                    monotonicNormalized.Assumptions
                    monotonicNormalized.Comparer
                    multiplier

            let clearTerm term =
                term * multiplier
                |> simplify
                |> Algebraic.expand
                |> simplify

            let clearSide expression =
                expression
                |> expressionTerms
                |> List.map clearTerm
                |> Sum
                |> simplify

            monotonicNormalized.OfExpr(
                comparer,
                clearSide monotonicNormalized.Left,
                clearSide monotonicNormalized.Right
            )

    let rec affineParts expr =
        if expr = focusVar then
            1Q, 0Q
        elif not (containsVar focusVar expr) then
            0Q, expr
        else
            match expr with
            | Sum terms ->
                terms
                |> List.fold
                    (fun (coefficient, constant) term ->
                        let termCoefficient, termConstant =
                            affineParts term

                        simplify (coefficient + termCoefficient),
                        simplify (constant + termConstant))
                    (0Q, 0Q)
            | Product factors ->
                let variableFactors, constants =
                    List.partition (containsVar focusVar) factors

                match variableFactors with
                | [ variableFactor ] ->
                    let coefficient, constant =
                        affineParts variableFactor

                    let scale = simplify (Product constants)
                    simplify (scale * coefficient),
                    simplify (scale * constant)
                | _ ->
                    invalidOp
                        "Only affine expressions in the focus variable can currently be rearranged safely."
            | _ ->
                invalidOp
                    "Only affine expressions in the focus variable can currently be rearranged safely."

    if not (containsVar focusVar normalized.Left)
       && not (containsVar focusVar normalized.Right) then
        invalidArg
            "focusVar"
            "The focus variable is not present in the inequality."
    else
        let leftCoefficient, leftConstant =
            affineParts normalized.Left

        let rightCoefficient, rightConstant =
            affineParts normalized.Right

        let coefficient =
            simplify (leftCoefficient - rightCoefficient)

        if coefficient = 0Q then
            invalidOp
                "The focus variable cancels from the inequality."

        let comparer =
            InEquality.comparisonAfterScaling
                normalized.Assumptions
                normalized.Comparer
                coefficient

        let right =
            simplify ((rightConstant - leftConstant) / coefficient)

        normalized.OfExpr(comparer, focusVar, right)

let invertFunction x expression = 
    let rec iter instrs opslist e = 
        let res, ops = reArrangeExprEquation instrs opslist x (e, x)
        match res with
        | Identifier(Symbol _) as y, inv when y = x -> inv, ops
        | _, inv ->
            let instrs' = $"Is it monomial in {fmt x}?"::"Did not completely reduce. Collecting terms"::[]
            let monom = Polynomial.collectTerms x e

            if Polynomial.isMonomial x monom then 
                iter ("Yes"::instrs') [id; id; id] monom
            else  
                inv, ("No"::instrs' @ instrs, id::id::id::opslist, (undefined, snd res))
    iter [] [] expression


let getCandidates (vset: Hashset<_>) vars knowns =
    knowns
    |> Seq.filter (fun (v1, e) ->
        let v1isVar = Expression.isVariable v1

        v1isVar
        && not (vset.Contains v1)
        && vars |> Seq.exists (fun (v, _) -> e |> containsVar v))

let getSolutions evaluate vset vars candidates =
    [ for (e, e2) in getCandidates vset vars candidates do
          match evaluate vars e2 with
          | None -> ()
          | Some v -> yield e, v ]

let iterativeSolveFilter neq eval vars knowns =
    let vset = vars |> Seq.map fst |> Hashset

    let rec loop cs tsols (vs: seq<_>) =
        let candidates = getCandidates vset vs knowns
        let sols = getSolutions eval vset vs candidates

        match sols with
        | [] -> List.concat tsols |> List.rev |> List.filter (fun (a, b) -> neq a b), List.rev cs
        | sols ->
            sols |> List.iter (fst >> vset.Add >> ignore)
            let vars' = sols @ List.ofSeq vs
            loop (List.ofSeq candidates :: cs) (sols :: tsols) vars'

    loop [] [] vars

let iterativeSolve eval vars knowns =
    iterativeSolveFilter (fun _ _ -> true) eval vars knowns

module Units =
    let formatSolved matches newline tx =
        let lookup = dict matches

        tx
        |> List.map (fun (x: Expression, u: Units) ->
            let asunit =
                match lookup.TryFindIt u.Unit with
                | Some u' -> (Units.toUnitQuantityValue u' u |> fmt) + space () + u'.AltUnit
                | _ -> Units.simplifyUnitDesc u

            sprintf "$%s = %s$" (x.ToFormattedString()) asunit)
        |> List.sort
        |> String.concat newline


//========================
