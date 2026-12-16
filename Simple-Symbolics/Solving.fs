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

/// The roots of a y^2 + b y + c, the root with + sqrt first.
let private quadraticFormula (a: Expression) (b: Expression) (c: Expression) =
    let d = sqrt (b ** 2 - 4 * a * c)
    Expression.simplify ((-b + d) / (2 * a)), Expression.simplify ((-b - d) / (2 * a))

let quadraticSolve x p =
    if Polynomial.isPolynomial x p && Polynomial.degree x p = 2Q then
        let coeffs = Polynomial.coefficients x p
        quadraticFormula coeffs.[2] coeffs.[1] coeffs.[0]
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

/// The sign of a numeric expression: exact for a Number, otherwise the sign of its float value.
let private signOf (e: Expression) =
    match e with
    | Number n -> n.Sign
    | _ -> Math.Sign(Expression.forceToFloat e)

/// The positive root, as a float, of g(z) = z^3 + c2 z^2 + c1 z + c0 with c0 < 0.
/// A safeguarded Newton iteration keeps a bracket lo < hi with g(lo) < 0 < g(hi). Each candidate is
/// a float, and the bracket follows the sign of g at the candidate as an exact rational, so the
/// bracket closes on a root of g rather than on a root of its float rounding.
/// None when a coefficient has no finite float value, when no finite upper endpoint has g > 0,
/// or when the root lies below the least positive float.
let private resolventRoot (c2: Expression) (c1: Expression) (c0: Expression) =
    let finite e = Expression.toFloat e |> Option.filter Double.IsFinite
    match finite c2, finite c1, finite c0 with
    | Some f2, Some f1, Some f0 ->
        let signAt z =
            let zq = Expression.fromFloat64 z
            signOf (((zq + c2) * zq + c1) * zq + c0)
        let newton z = z - (((z + f2) * z + f1) * z + f0) / ((3.0 * z + 2.0 * f2) * z + f1)
        // z is the last candidate; a Newton step that did not halve the bracket makes the next step a bisection.
        // A proposal is used only strictly inside the bracket, so a NaN or infinite proposal never sets an endpoint.
        let rec refine lo hi z halved =
            let mid = lo + (hi - lo) / 2.0
            // A bracket that closes against 0 holds a root below the least positive float.
            if mid <= lo || mid >= hi then (if lo = 0.0 then None else Some hi)
            else
                let n = newton z
                let next = if halved && lo < n && n < hi then n else mid
                match signAt next with
                | 0 -> Some next
                | s ->
                    let lo', hi' = if s < 0 then next, hi else lo, next
                    refine lo' hi' next (2.0 * (hi' - lo') <= hi - lo)
        // The float Cauchy bound 1 + max |ci|, inflated for the rounding of the ci, only proposes the upper
        // endpoint. The exact sign of g confirms it, and the endpoint doubles while g is not positive there.
        let rec upper hi =
            if not (Double.IsFinite hi) then None
            else
                match signAt hi with
                | 0 -> Some hi
                | s when s > 0 -> refine 0.0 hi hi true
                | _ -> upper (2.0 * hi)
        upper ((1.0 + List.max [ Math.Abs f2; Math.Abs f1; Math.Abs f0 ]) * (1.0 + 1e-15))
    | _ -> None

/// The exact roots y + shift of y^4 + p y^2 + r, a quadratic in u = y^2.
let private biquadraticRoots shift p r =
    let fromSquare (u: Expression) nonnegative =
        if nonnegative then
            let y = Expression.simplify (sqrt u)
            [ Complex(shift + y, 0Q); Complex(shift - y, 0Q) ]
        else
            let y = Expression.simplify (sqrt (-u))
            [ Complex(shift, y); Complex(shift, -y) ]
    let sp, sr = signOf p, signOf r
    if signOf (p ** 2 - 4Q * r) >= 0 then
        let larger, smaller = quadraticFormula 1Q p r
        fromSquare larger (sp <= 0 || sr <= 0) @ fromSquare smaller (sp <= 0 && sr >= 0) |> List.toArray
    else
        // r > 0 here, and the roots are y = ±alpha ± i beta.
        let rootR = sqrt r
        let alpha = Expression.simplify (sqrt ((rootR - p / 2Q) / 2Q))
        let beta = Expression.simplify (sqrt ((rootR + p / 2Q) / 2Q))
        [| for re in [ shift + alpha; shift - alpha ] do
               for im in [ beta; -beta ] -> Complex(re, im) |]

/// The float roots y + shift of y^4 + p y^2 + q y + r with q <> 0, from the real factorisation
/// (y^2 + s y + t)(y^2 - s y + v) with s^2 = z a positive root of the resolvent cubic.
/// [||] when the resolvent root has no binary64 bracket, or when a non-real pair lies too close
/// together to separate in binary64.
let private ferrariRoots shift p q r =
    let disc =
        256Q * r ** 3 - 128Q * p ** 2 * r ** 2 + 144Q * p * q ** 2 * r - 27Q * q ** 4
        + 16Q * p ** 4 * r - 4Q * p ** 3 * q ** 2
    let p2r = p ** 2 - 4Q * r
    match resolventRoot (2Q * p) p2r (-(q ** 2)) with
    | None -> [||]
    | Some z ->
        let s = Math.Sqrt z
        let pf, qf, shiftf = Expression.forceToFloat p, Expression.forceToFloat q, Expression.forceToFloat shift
        let w1 = -z - 2.0 * pf + 2.0 * qf / s
        let w2 = -z - 2.0 * pf - 2.0 * qf / s
        // The exact real-root count fixes the sign of each radicand; w1 - w2 = 4q/s decides which
        // radicand is nonnegative when there are two real roots.
        let nonnegative1, nonnegative2 =
            match signOf disc with
            | 0 -> w1 >= 0.0, w2 >= 0.0
            | sd when sd < 0 -> signOf q > 0, signOf q < 0
            | _ ->
                let four = signOf p < 0 && signOf p2r > 0
                four, four
        let roots centre (w: float) nonnegative =
            let h = Math.Sqrt(Math.Abs w) / 2.0
            if nonnegative then [ Numerics.Complex(centre + h, 0.0); Numerics.Complex(centre - h, 0.0) ]
            else [ Numerics.Complex(centre, h); Numerics.Complex(centre, -h) ]
        // A radicand that must be negative but computes as 0 belongs to an unseparable non-real pair;
        // a zero imaginary part would pass that pair as real.
        if (not nonnegative1 && w1 = 0.0) || (not nonnegative2 && w2 = 0.0) then [||]
        else
            roots (shiftf - s / 2.0) w1 nonnegative1 @ roots (shiftf + s / 2.0) w2 nonnegative2
            |> List.map Complex.ofNumericsComplex
            |> List.toArray

/// The four roots of a x^4 + b x^3 + c x^2 + d x + e from its coefficients, constant term first.
/// Returns [||] when a coefficient has no float value, or when the resolvent root or the roots
/// cannot be resolved in binary64.
let quarticSolve (coeffs: Expression[]) =
    if coeffs.Length <> 5 || Array.exists (Expression.toFloat >> Option.isNone) coeffs then
        [||]
    else
        let a = coeffs[4]
        let b, c, d, e = coeffs[3] / a, coeffs[2] / a, coeffs[1] / a, coeffs[0] / a
        // x = y + shift gives the depressed quartic y^4 + p y^2 + q y + r.
        let shift = -b / 4Q
        let p = c - 3Q * b ** 2 / 8Q
        let q = d - b * c / 2Q + b ** 3 / 8Q
        let r = e - b * d / 4Q + b ** 2 * c / 16Q - 3Q * b ** 4 / 256Q
        if signOf q = 0 then biquadraticRoots shift p r else ferrariRoots shift p q r


module Polynomial =
    //Sometimes there might be rational coefficients. So multiply by denominators to get out integers.
    ///Returns Least Common multiple of denominator coefficients and polynomial with integer coefficients from multiplying by lcm
    let toIntegerCoefficients x fx =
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

    ///Distinct rational roots of fx, by the rational root theorem: after scaling fx to integer
    ///coefficients, every nonzero root p/q in lowest terms has p dividing the lowest nonzero
    ///coefficient and q dividing the leading one. Returns [] if a coefficient is not a rational
    ///number, except that a zero constant term still establishes a zero root. Nonzero candidates are skipped if a required coefficient is outside int32 range
    ///(factorsExpr's limit); a zero root can still be returned.
    let private rationalRoots x fx =
        let coeffs = Polynomial.coefficients x (toIntegerCoefficients x fx |> snd)

        match Array.tryFind ((<>) 0Q) coeffs with
        | Some lowest when Array.forall Expression.isInteger coeffs ->
            let leading = coeffs.[coeffs.Length - 1]
            //Horner evaluation; coeffs are ordered from the constant term up
            let eval r = Array.foldBack (fun c acc -> acc * r + c) coeffs 0Q

            let candidates =
                match factorsExpr (abs lowest), factorsExpr (abs leading) with
                | Some ps, Some qs -> [ for p in ps do for q in qs do yield p / q; yield -p / q ]
                | _ -> []

            [ if coeffs.[0] = 0Q then yield 0Q
              yield! List.distinct candidates |> List.filter (fun r -> eval r = 0Q) ]
        | Some _ when coeffs.[0] = 0Q -> [0Q]
        | _ -> []

    ///Splits fx into linear factors, one per rational root counted with multiplicity, and what is
    ///left over. A root p/q gives the factor q*x - p; a linear remainder is itself returned as a
    ///factor, whatever its coefficients. Returns ((factor, root) list, rest), where fx equals the
    ///product of the factors times rest. No further rational roots were found in rest;
    ///it need not be irreducible, and candidate limits can leave rational roots undiscovered.
    let rationalLinearFactors x fx =
        let rec loop found fx =
            if Polynomial.degree x fx = 1Q then
                //coefficients, not coefficient x 0, which is Undefined when there is no constant term
                let coeffs = Polynomial.coefficients x fx
                (fx, -coeffs.[0] / coeffs.[1]) :: found, 1Q
            else
                match rationalRoots x fx with
                | [] -> found, fx
                | roots ->
                    let linear =
                        [ for r in roots -> Rational.denominator r * x - Rational.numerator r, r ]

                    let p = linear |> List.map fst |> List.reduce (*) |> Algebraic.expand
                    let fx', rem = Polynomial.divide x fx p

                    if rem <> 0Q then
                        failwith "Polynomial factoring unexpected error"

                    loop (List.rev linear @ found) fx'

        if Polynomial.isPolynomial x fx then
            let found, rest = loop [] fx
            List.rev found, rest
        else [], fx

    ///Splits off linear factors for the rational roots found (see rationalLinearFactors).
    ///A linear remainder is also returned as a factor, even if its root is not rational.
    ///Quadratic remainders with symbolic coefficients are split using quadraticSolve,
    ///with their leading coefficient retained.
    ///Any remaining polynomial is kept as one factor, so the product always equals fx.
    ///That factor is not necessarily irreducible:
    ///x^4 + 3x^2 + 2 = (x^2 + 1)(x^2 + 2) comes back whole. Rational-coefficient quadratics with
    ///irrational or complex roots, like x^2 - 2 and x^2 + 1, stay whole; use quadraticSolve for their roots.
    ///Returns (Some product, or None if no linear factors were found; the extracted roots).
    let factor x fx =
        let linear, rest = rationalLinearFactors x fx
        let linear, rest =
            if Polynomial.isPolynomial x rest && Polynomial.degree x rest = 2Q then
                let coeffs = Polynomial.coefficients x rest
                let symbolic =
                    coeffs |> Array.exists (fun c ->
                        Structure.collectAll (function Identifier _ as v -> Some v | _ -> None) c
                        |> Seq.isEmpty |> not)
                if symbolic then
                    let r1, r2 = quadraticSolve x rest
                    linear @ [ x - r1, r1; x - r2, r2 ], coeffs.[2]
                else linear, rest
            else linear, rest
        let factors = List.map fst linear

        (match linear with
         | [] -> None
         | _ when rest = 1Q -> Some(Product factors)
         | _ when Polynomial.degree x rest = 0Q -> Some(Product(rest :: factors))
         | _ -> Some(Product(factors @ [ rest ]))),
        List.map snd linear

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
  

[<RequireQualifiedAccess>]
type ScalarDomain = Real | Complex

[<RequireQualifiedAccess>]
type UnresolvedReason =
    | ComplexExponentialFamily
    /// The real domain inverts this function; the complex preimage is not supported.
    | ComplexPreimage of Function
    | Other of string
    override this.ToString() =
        match this with
        | ComplexExponentialFamily -> "The complex exponential has a periodic family of solutions."
        | ComplexPreimage fn -> $"The complete preimage of {fn} is unresolved in the Complex domain."
        | Other reason -> reason

[<RequireQualifiedAccess>]
type SolveOutcome =
    | ExactRoot of Expression
    | ApproximateRoot of Expression
    | AllValues
    | Unresolved of Equation * UnresolvedReason

type SolveBranch =
    { Conditions: Expression list
      Outcome: SolveOutcome }

let private branch conditions outcome = { Conditions = conditions; Outcome = outcome }

let private hasApproximation =
    Core.Structure.exists (function Approximation _ -> true | _ -> false)

let rec private invalidScalar expression =
    match expression with
        | Undefined | ComplexInfinity | PositiveInfinity | NegativeInfinity -> true
        | Approximation (Real r) -> not (Double.IsFinite r)
        | Approximation (Approximation.Complex c) -> not (Double.IsFinite c.Real && Double.IsFinite c.Imaginary)
        | _ -> MathNet.Symbolics.Structure.fold (fun found child -> found || invalidScalar child) false expression

let private root conditions value =
    let outcome =
        if hasApproximation value then SolveOutcome.ApproximateRoot value
        else SolveOutcome.ExactRoot value
    branch conditions outcome

let private residual conditions equation reason =
    branch conditions (SolveOutcome.Unresolved (equation, UnresolvedReason.Other reason))

let private constantEquation conditions left right =
    let all guards = [branch guards SolveOutcome.AllValues]
    if left = right then all conditions
    else
        match left - right with
        | Number n -> if n.IsZero then all conditions else []
        | _ -> all ((left ==. right) :: conditions)

let private polynomialSolutions domain target polynomial =
    let unresolved p reason = residual [] (Equation(p, 0Q)) reason
    let coefficients = Polynomial.coefficients target polynomial
    // A symbolic leading coefficient can vanish. The factor helpers assume fixed degree.
    let leading = Array.last coefficients
    match leading with
    | Number n when not n.IsZero ->
        let factors, rest = Polynomial.rationalLinearFactors target polynomial
        let known = factors |> List.map (snd >> root [])
        let unavailable () = [unresolved rest "The remaining polynomial has no complete supported formula."]
        let fromFormula approximate values =
            if List.isEmpty values || List.exists invalidScalar values then unavailable ()
            else values |> List.map (fun v -> if approximate then branch [] (SolveOutcome.ApproximateRoot v) else root [] v)
        let remainder =
            match Polynomial.degree target rest with
            | IsIntegerLiteral 0 -> constantEquation [] rest 0Q
            | IsIntegerLiteral 2 ->
                let c = Polynomial.coefficients target rest
                let d = c.[1] ** 2 - 4 * c.[2] * c.[0]
                let roots () = let a,b = quadraticSolve target rest in fromFormula false [a;b]
                match domain, d with
                | ScalarDomain.Complex, _ -> roots ()
                | ScalarDomain.Real, Number n -> if n.IsNegative then [] else roots ()
                | _ -> [unresolved rest "The sign of the quadratic discriminant is unknown."]
            | IsIntegerLiteral 3 | IsIntegerLiteral 4 ->
                let coeffs = Polynomial.coefficients target rest
                let cubic = coeffs.Length = 4
                if domain = ScalarDomain.Real then
                    [unresolved rest "The real roots of the remaining polynomial require certification."]
                else
                    let values = if cubic then cubicSolveSymbolic coeffs else quarticSolve coeffs
                    let expressions = values |> Array.map Complex.toExpression |> Array.toList
                    fromFormula (not cubic || List.exists hasApproximation expressions) expressions
            | _ -> unavailable ()
        known @ remainder
    | _ -> [unresolved polynomial "The leading coefficient may vanish and change the polynomial degree."]

let solveForCheckedWithTrace domain target (equation: Equation) =
    let free = MathNet.Symbolics.Structure.freeOf target
    let initial =
        if free equation.Left && not (free equation.Right) then equation.Right, equation.Left
        else equation.Definition
    let (|Reciprocal|_|) = function
        | Power (baseValue, AsBigInteger n) when n < 0I -> Some (baseValue, -n)
        | _ -> None
    let addGuard condition guards =
        if List.contains condition guards then guards else condition :: guards
    let nonzeroGuard expression guards =
        match expression with
        | Number n when not n.IsZero -> guards
        | _ -> addGuard (expression <>. 0Q) guards
    // Check the original operands before arithmetic can cancel a denominator.
    let rec inputGuards guards = function
        | Reciprocal (b, _) when free b ->
            inputGuards guards b |> Option.map (nonzeroGuard b)
        | Product terms | Sum terms -> guardTerms guards terms
        | Power (b, AsBigInteger n) when n >= 0I -> inputGuards guards b
        | Function ((Exp | Abs | Sin | Cos), arg) -> inputGuards guards arg
        | Function (Ln, Number n) -> if n.IsPositive then Some guards else None
        | Function (Ln, arg) when free arg ->
            let defined = if domain = ScalarDomain.Real then arg >. 0Q else arg <>. 0Q
            inputGuards guards arg |> Option.map (addGuard defined)
        | Power (Number n, Number p) when n.IsPositive || (not n.IsZero && p.IsInteger) || (n.IsZero && p.IsPositive) -> Some guards
        | Constant Constant.I | Approximation (Approximation.Complex _) when domain = ScalarDomain.Real -> None
        | Number _ | Identifier _ | Parameter _ | Constant _ | Approximation _ -> Some guards
        | _ -> None
    and guardTerms guards terms =
        (Some guards, terms) ||> List.fold (fun acc term -> acc |> Option.bind (fun g -> inputGuards g term))
    // Real symbols give these expressions real values wherever the real domain defines them.
    let rec realValued = function
        | Number _ | Identifier _ | Parameter _ | Approximation (Approximation.Real _) -> true
        | Constant c -> c <> Constant.I
        | Sum terms | Product terms -> List.forall realValued terms
        | Power (b, AsBigInteger _) -> realValued b
        | Function ((Exp | Ln | Abs | Sin | Cos), arg) -> realValued arg
        | _ -> false
    // The variable is the target, or the symbol that stands for a function kernel.
    let polynomialBranches conditions variable p =
        let collected = Polynomial.collectTerms variable p
        if Polynomial.degree variable collected = 1Q then
            let coeffs = Polynomial.coefficients variable collected
            // The coefficients are expanded, so expanding the negation only distributes the sign.
            let rhs = Algebraic.expand (-coeffs.[0])
            let a = coeffs.[1]
            match a with
            | Number n when not n.IsZero -> [root conditions (rhs / a)]
            | Reciprocal (b, _) when MathNet.Symbolics.Structure.freeOf variable b && List.contains (b <>. 0Q) conditions ->
                [root conditions (rhs / a)]
            | _ ->
                let divided = root ((a <>. 0Q) :: conditions) (rhs / a)
                divided :: constantEquation ((a ==. 0Q) :: conditions) rhs 0Q
        else
            polynomialSolutions domain variable collected
            |> List.map (fun b -> { b with Conditions = conditions @ b.Conditions })
    let rec isolate afterSplit conditions left right rightDefined instructions operations =
        let result branches = branches, (instructions, operations, initial)
        let stop reason = result [residual conditions (Equation(left,right)) reason]
        let step label op next guards =
            isolate afterSplit guards next (op right) rightDefined (label :: instructions) (op :: operations)
        let polynomial () =
            match inputGuards conditions left with
            | Some conditions when rightDefined ->
                let p = Algebraic.expand (left - right)
                let several () = result [residual conditions (Equation(left,right)) "Several target-dependent terms remain."]
                if free p then result (constantEquation conditions p 0Q)
                elif Polynomial.isPolynomial target p then result (polynomialBranches conditions target p)
                else
                    // The target may occur inside one function application only. Solve for the
                    // application as a whole, then invert the function for each exact value.
                    match Polynomial.variables p |> Seq.filter (free >> not) |> Seq.toList with
                    | [Function _ as kernel] ->
                        let names = FreshVar("kernel")
                        let w =
                            Seq.initInfinite (fun _ -> names.next())
                            |> Seq.find (fun v ->
                                v <> target && List.forall (MathNet.Symbolics.Structure.freeOf v) (p :: conditions))
                        let q = MathNet.Symbolics.Structure.substitute kernel w p
                        if free q && Polynomial.isPolynomial w q then
                            let restore = MathNet.Symbolics.Structure.substitute w kernel
                            polynomialBranches conditions w q
                            |> List.collect (fun b ->
                                match b.Outcome with
                                | SolveOutcome.ExactRoot value ->
                                    // A new condition marks the coefficient split.
                                    let split = afterSplit || b.Conditions <> conditions
                                    fst (isolate split b.Conditions kernel value true instructions operations)
                                | SolveOutcome.ApproximateRoot _ ->
                                    // An estimate cannot choose inverse branches or stand in an equivalent equation.
                                    [residual b.Conditions (Equation(left,right))
                                        $"Only numerical candidates are available for {fmt kernel}."]
                                | SolveOutcome.AllValues -> [b]
                                | SolveOutcome.Unresolved (eq, reason) ->
                                    [branch b.Conditions (SolveOutcome.Unresolved (Equation(restore eq.Left, restore eq.Right), reason))])
                            |> List.distinct
                            |> result
                        else several ()
                    | _ -> several ()
            | _ -> stop "The equation contains a domain restriction or unsupported operation."
        match left with
        | _ when left = target && free right ->
            if invalidScalar right then stop "The isolated value is undefined."
            elif rightDefined then result [root conditions right]
            else stop "The domain of the isolated value is unresolved."
        | _ when free left && free right && rightDefined ->
            match inputGuards conditions left with
            | Some guards -> result (constantEquation guards left right)
            | None -> stop "The domain of the constant equation is unresolved."
        | _ when not (free right) -> polynomial ()
        | Sum terms ->
            let dependent, constants = List.partition (free >> not) terms
            match dependent, constants, guardTerms conditions constants with
            | _ :: _, _ :: _, Some guards ->
                let c = sum constants
                step $"subtract {fmt c}" (fun r -> r - c) (sum dependent) guards
            | _ -> polynomial ()
        | Product factors ->
            let dependent, constants = List.partition (free >> not) factors
            let reciprocals, others =
                constants |> List.partition (function Reciprocal _ -> true | _ -> false)
            match reciprocals, dependent, others, guardTerms conditions constants with
            | _ :: _, _ :: _, _, Some guards ->
                let multiplier = 1Q / product reciprocals
                step $"multiply by {fmt multiplier}" (fun r -> r * multiplier) (product (dependent @ others)) guards
            | [], _ :: _, _ :: _, Some conditions ->
                let c = product constants
                match c with
                | Number n when not n.IsZero -> step $"divide by {fmt c}" (fun r -> r / c) (product dependent) conditions
                | _ when rightDefined ->
                    let next = product dependent
                    let guards = (c <>. 0Q) :: conditions
                    let nonzero, trace =
                        if not afterSplit then
                            isolate true guards next (right / c) rightDefined
                                ($"divide by {fmt c}" :: instructions) ((fun r -> r / c) :: operations)
                        else result [residual guards (Equation(next, right / c)) "A further conditional rearrangement is required."]
                    // Only the steps before the split are common to both branches.
                    let zero =
                        constantEquation ((c ==. 0Q) :: conditions) 0Q right
                        |> List.map (fun b ->
                            match inputGuards b.Conditions next with
                            | Some guards -> { b with Conditions = guards }
                            | None -> residual b.Conditions (Equation(left, right)) "The original denominator must be defined.")
                    if zero.IsEmpty then nonzero, trace else result (nonzero @ zero)
                | _ -> polynomial ()
            | _ -> polynomial ()
        | Reciprocal (arg, n) when rightDefined ->
            if right = 0Q then result []
            else step "take reciprocals" (fun r -> 1Q / r) (arg ** (Expression.FromInteger n)) (nonzeroGuard right conditions)
        // exp(u) = r and |u| = r have further solutions when u is not real, such as t = 0 in |t + i| = 1.
        | Function (Exp, arg) when domain = ScalarDomain.Real && rightDefined && realValued arg ->
            match right with
            | Number n when not n.IsPositive -> result []
            | Number _ -> step "take the natural logarithm" ln arg conditions
            | _ -> step "take the natural logarithm" ln arg ((right >. 0Q) :: conditions)
        | Function (Exp, _) when domain = ScalarDomain.Complex ->
            result [branch conditions (SolveOutcome.Unresolved (Equation(left,right), UnresolvedReason.ComplexExponentialFamily))]
        | Function (Ln, arg) when domain = ScalarDomain.Real && rightDefined ->
            step "exponentiate" exp arg conditions
        | Function (Abs, arg) when domain = ScalarDomain.Real && rightDefined && realValued arg ->
            // For a real u, |u| = r holds exactly when r >= 0 and u is r or -r. The branches share no later step.
            let branches guards values =
                values
                |> List.collect (fun value -> fst (isolate afterSplit guards arg value rightDefined instructions operations))
                |> result
            match right with
            | Number n when n.IsNegative -> result []
            | Number n when n.IsZero -> branches conditions [right]
            | Number _ | Function (Exp, _) -> branches conditions [right; -right]
            | _ -> branches (addGuard (right >=. 0Q) conditions) [right; -right]
        | Function ((Ln | Abs) as fn, _) when domain = ScalarDomain.Complex ->
            result [branch conditions (SolveOutcome.Unresolved (Equation(left,right), UnresolvedReason.ComplexPreimage fn))]
        | Function (fn, _) -> stop $"The complete preimage of {fn} is unresolved in the {domain} domain."
        | _ -> polynomial ()
    match target with
    | Identifier _ when invalidScalar equation.Left || invalidScalar equation.Right ->
        Result.Error "A scalar equation contains an undefined or nonfinite value."
    | Identifier _ ->
        let left, right = initial
        let guards = inputGuards [] right
        Result.Ok (isolate false (Option.defaultValue [] guards) left right guards.IsSome [] [])
    | _ -> Result.Error "The solve target must be a symbol."

let solveForChecked domain target equation =
    solveForCheckedWithTrace domain target equation |> Result.map fst

let private projectionError detail =
    invalidOp $"{detail} Use solveForChecked."

let solveForWithTrace target equation =
    match solveForCheckedWithTrace ScalarDomain.Complex target equation with
    | Result.Error reason -> invalidArg "equation" reason
    | Result.Ok (branches, trace) ->
        let project = function
            | { Conditions = []; Outcome = SolveOutcome.ExactRoot value }
            | { Conditions = []; Outcome = SolveOutcome.ApproximateRoot value } -> Equation(target, value)
            | { Outcome = SolveOutcome.Unresolved (eq, reason) } -> projectionError $"Unresolved: {eq}. {reason}"
            | { Conditions = _::_ as guards } -> projectionError ("Conditional solution: " + (List.map fmt guards |> String.concat " and ") + ".")
            | _ -> projectionError "Every value of the target is a solution."
        List.map project branches, trace

let solveFor target equation = solveForWithTrace target equation |> fst

let reArrangeEquation target equation =
    match solveFor target equation with
    | [isolated] -> isolated
    | _ -> projectionError "Rearrangement requires exactly one root."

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

/// Rearranges an inequality using the direct interval facts in the asserted propositions.
let reArrangeInEqualityWithAssumptions assumptions focusVar inequality =
    let intervals = assumptionIntervals assumptions

    inequality
    |> withIntervals (seq { for KeyValue(expression, interval) in intervals -> expression, interval })
    |> reArrangeInEquality focusVar

let invertFunction x expression =
    let fresh = FreshVar("inverse")
    let output = Seq.initInfinite (fun _ -> fresh.next()) |> Seq.find (fun v -> MathNet.Symbolics.Structure.freeOf v expression && v <> x)
    match solveForWithTrace x (Equation(expression, output)) with
    | [solution], (instructions, operations, _) ->
        MathNet.Symbolics.Structure.substitute output x solution.Right, (instructions, operations, (expression, x))
    | _ -> projectionError "An inverse requires exactly one root."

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
