namespace MathNet.Symbolics
open MathNet.Symbolics.Core
open Utils 
open NumberProperties 
open MathNet.Numerics

/// <summary>Logarithmic identities as composable expression surgery tools.
/// Expand, contract, change base, apply power rules — each is a named transformation
/// for step-by-step reasoning rather than a monolithic simplify.</summary>
module Logarithm =
    open MathNet.Symbolics.Operators 
    open NumberProperties 

    /// <summary>Changes the base of a logarithm to a target base.
    /// Use when you need a specific base for matching a known identity or form.</summary>
    let changeOfBaseRule targetBase =
        function
        | FunctionN(Log, [ b; x ]) ->
            match targetBase with
            | Constant Constant.E -> ln x / ln b
            | _ -> log targetBase x / log targetBase b
        | Function(Ln as f, x) | Function(Log as f, x) ->
            let b =
                match f with
                | Ln -> Constants.e
                | Log -> 10Q
                | _ -> failwith "unreachable"
            match targetBase with
            | Constant Constant.E -> ln x / ln b
            | _ -> log targetBase x / log targetBase b
        | x -> x

    /// <summary>Expands log(a*b) into log a + log b. Also handles log(1/x) → -log x, log(a/b) → log a - log b,
    /// and log of a product-sum over an index variable into a summation of logs.
    /// Use to break apart products inside logs into simpler pieces.</summary>
    let expand =
        function
        | Function (Ln,Power (x,n)) when n = -1Q -> -ln x
        | FunctionN (Log,[b; Power (x,n)]) when n = -1Q ->
            log b 1Q - log b x
        | Function (Ln, NonIntegerRational (a,b)) -> ln (ofBigInteger a) - ln (ofBigInteger b)
        | FunctionN(Log, [b; NonIntegerRational (n,m)]) -> log b (ofBigInteger n) - log b (ofBigInteger m)
        | Function(Ln, Products(fx,var,start, stop)) -> summation var start stop (ln fx)
        | Function(Ln, Product l) ->
            Sum(List.map (function
                    | Power(x, n) when n = -1Q -> -ln x
                    | x -> ln x) l)
        | FunctionN(Log, [b;Product l]) ->
            Sum(List.map (function
                    | Power(x, n) when n = -1Q -> -log b x
                    | x -> log b x) l)
        | f -> f

    /// <summary>Contracts a sum of log terms into a single log of a product: log a + log b → log(a*b).
    /// Use to combine scattered log terms back into one expression (reverse of expand).</summary>
    let contract =
        function
        | Sum l as f ->
            let logs, rest =
                List.partition (function
                    | Function(Ln, _) -> true
                    | Product [ n; Function(Ln, _) ] when n = -1Q -> true
                    | _ -> false) l

            let logs' =
                logs
                |> List.map (function
                       | Product [ n; Function(Ln, x) ] when n = -1Q -> 1 / x
                       | Function(Ln, x) -> x
                       | _ -> failwith ("should \"never\" occur error encountered in Logarithm.contract with " + (Infix.format f)))

            match logs' with
            | [] -> f
            | _ -> ln (Product logs') + Sum rest
        | f -> f

    /// <summary>Applies log(x^n) → n*log(x) to a single log expression.</summary>
    let private powerRuleSingle =
        function
        | Function(Ln, Power(x, n)) -> n * Function(Ln, x)
        | FunctionN(Log, [b; Power(x, n)]) -> n * FunctionN(Log, [b;x])
        | f -> f

    /// <summary>Applies log(x^n) → n*log(x) recursively through products and sums.
    /// Use to move exponents out of logs, converting multiplicative structure into additive structure.</summary>
    let rec powerRule =
        function
        | Product l -> Product(List.map powerRule l)
        | Sum l -> Sum(List.map powerRule l)
        | f -> powerRuleSingle f

    /// <summary>Reverses the power rule: a*log(x) → log(x^a), distributing the coefficient into the log.
    /// Use to collapse a scalar multiple back into the log argument (reverse of powerRule).</summary>
    let powerRuleReverse vx =
        match vx with
        | Product[a; Function(Ln, x)] -> Function(Ln, (x**a))
        | Product[a; FunctionN(Log, [b;x])] -> FunctionN(Log,[b; (x**a)])
        | Product ps as f ->
            let haslog, rest = List.partition Expression.containsLog ps
            match haslog with 
            | [FunctionN(Log, [b;x])] -> FunctionN(Log, [b; (x** Product rest)] )
            | [Function(Ln, x)] -> Function(Ln, (x** Product rest) )
            | _ -> f 
        | f -> f 

    /// <summary>Simplifies basic logarithmic identities: ln(e^x)=x, log_a(a^x)=x, log_a(a)=1, log_a(1)=0.
    /// Use as a final cleanup step after applying other log rules to collapse trivial log forms.</summary>
    let Simplify = function
        | Function(Ln, Power(Constant Constant.E, x))
        | Function(Ln, Function(Exp, x)) -> x
        | FunctionN(Log, [_;n]) when n = 1Q -> 0Q
        | FunctionN(Log, [a;Power(b,x)]) when a = b ->  x 
        | FunctionN(Log, [a;b]) when a = b -> 1Q
        | FunctionN(Log, [Approximation (Real b); Number a]) 
        | FunctionN(Log, [Number a;Approximation (Real b)]) as z ->  
            if a = BigRational.fromFloat64 b then 1Q 
            else z  
        | Power(Constant Constant.E, Function(Ln,x))
        | Function(Exp, Function(Ln, x)) -> x
        | x -> x 

    /// <summary>Evaluates log/ln of numeric arguments to BigRational approximations.
    /// Use when all arguments are known numbers and you want the result as a rational value.</summary>
    let eval = function 
        | Function(Ln, Number n) -> Number (BigRational.log n)
        | FunctionN(Log, [Number b; Number n]) -> Number (BigRational.log n / BigRational.log b)
        | x -> x    

/// <summary>Exponent rules as composable expression surgery tools.
/// Unlike a black-box "simplify", each function applies a single named algebraic transformation
/// so you can compose them step-by-step to solve equations, prepare for integration, or build proofs.</summary>
module Exponents =
    /// <summary>Peels off a known numeric power from a symbolic exponent: b^r → b^n * hold(b^(r-n)).
    /// Use when solving exponential equations (e.g. 2^(x+3)=16 → factor out 2^3 to isolate x)
    /// or simplifying before differentiation (e.g. e^(x+5) → e^5 * e^x, then diff the e^x part).</summary>
    let shiftPowerLeft (n:Expression) =
        function
        | Power(b, r) ->
             (b ** n * hold(Power(b, r - n)))
        | f -> f

    /// <summary>Like shiftPowerLeft but wraps r in hold before subtracting.
    /// b^r → b^n * hold(b^(hold(r) - n)). The exponent subtraction stays as an unsimplified expression tree.
    /// Use when you want to preserve the original exponent structure for later manipulation.</summary>
    let shiftPowerLeftRaw (n:Expression) =
        function
        | Power(b, r) ->
             (b ** n * hold(Power(b, hold r - n)))
        | f -> f

    /// <summary>Distributes power over a sum: e^(a+b) → e^a * e^b, b^(a+b) → b^a * b^b.
    /// Use when an exponent is a sum and you want to decompose into separate factors
    /// (e.g. before integrating each part separately, or simplifying a product of exponentials).</summary>
    let splitPower =
        function
        | Function(Exp, Sum l) ->
            Core.Expression.simplifyLite (List.map (exp >> hold) l |> Product)
        | Power(b, (Sum l)) ->
            Core.Expression.simplifyLite (List.map (fun e -> hold(b ** e)) l |> Product)
        | f -> f

    /// <summary>Normalizes exp(x) to Power(E, x). Use before applying power rules that match on Power patterns.</summary>
    let replaceExpToE = function
        | Function(Exp, x) -> 
            Power(Constant (Constant.E),x)
        | f -> f

    /// <summary>Normalizes Power(E, x) to exp(x). Use before applying rules that match on Function(Exp, _) patterns.</summary>
    let replaceEtoExp = function
        | Power(Constant (Constant.E),x) -> 
            Function(Exp, x)
        | f -> f 

    /// <summary>Collapses nested powers: (x^a)^b → x^(a*b). Also distributes exponent over a product: (a*b)^p → a^p * b^p.
    /// Use to simplify nested power expressions, or expand a power over a product into individual powers.</summary>
    let powerRule = function
        | Power(Power(x, a), b) -> Power(x, (a * b))
        | Power(Product l, b) ->   
            let rec loop acc = function
                | [] -> Product acc
                | (Power(x, a))::xs -> loop (Power(x, (a * b))::acc) xs
                | x::xs -> loop (x**b::acc) xs
            loop [] l 
        | x -> x 

    /// <summary>Groups a product exponent into a nested power: a^(x*y) → (a^x)^y.
    /// Use when you want to factor out a symbolic component of an exponent for substitution
    /// (e.g. a^(2x) → (a^2)^x, then substitute u = a^2).
    /// When dohold=true, wraps the inner power in hold to prevent immediate simplification.</summary>
    let powerRuleRev dohold = function
        | Power(a,Product[Number _ as n;x;y]) ->
            let res = a**(n*x)
            if dohold then (hold res)**y else res**y
        | Power(a,Product[x;y]) ->
            let res = a**x
            if dohold then (hold res)**y else res**y
        | x -> x

    /// <summary>Alternate reverse power rule: a^(x*y) → (a^y)^x. Swaps which factor is grouped first.
    /// Use when the other grouping is more convenient (e.g. a^(2x) → (a^x)^2).</summary>
    let powerRuleRevAlt dohold = function
        | Power(a,Product[Number _ as n;x;y]) ->
            let res = a**(n*y)
            if dohold then (hold res)**x else res**x
        | Power(a,Product[x;y]) ->
            let res = a**y
            if dohold then (hold res)**x else res**x
        | x -> x

    /// <summary>Combines products of like bases by summing exponents: a^2 * a^3 → a^5, a * a^2 → a^3.
    /// Use to collect scattered powers of the same base into a single term (forward direction of the product rule).</summary>
    let productRule =
        // To apply the product rule of exponents, first I want to take a product and extract all which qualify.
        function
        | Product ls ->
            let qualify, rest =
                ls
                |> List.partition (function
                    | Identifier _
                    | Power _ -> true
                    | _ -> false)

            //Of those that qualify, group by their base.
            let grouped =
                qualify
                |> List.groupBy (function
                    | Identifier _ as x
                    | Power(x, _) -> x
                    | y -> y)

            //The task now is to sum by the exponents and raise to this new power
            let groupedPowers =
                grouped
                |> List.map (fun (x, xs) ->
                    let exponents =
                        xs
                        |> List.sumBy (function
                            | Identifier _ -> 1Q
                            | Power(_, n) -> n
                            | _ -> 0Q) //unreachable by def of partition
                    x ** exponents)

            //Now combine with rest
            Product(rest @ groupedPowers)
        | x -> x

    /// <summary>Distributes a power over a fraction: (a/b)^n → a^n / b^n.
    /// Use when a rational expression is raised to a power and you want to simplify each part independently.</summary>
    let expandRationalPower = function
        | Power(a,b) as x ->
            let den = Rational.denominator a 
            if den = 1Q then x
            else
                let num = Rational.numerator a
                num**b/(den**b) 
        | x -> x

    /// <summary>Drops a leading negative rational coefficient from a number or product without wrapping symbolic terms in abs.</summary>
    let internal dropNegativeCoefficient = function
        | Number n when n < 0N -> Number -n
        | Product (Number n :: _) as e when n < 0N -> -e
        | e -> e

    /// <summary>Reverse of the power-of-a-product rule: a^n * b^n → (a*b)^n.
    /// Groups terms in a product by their exponent (ignoring sign), divides out the common exponent
    /// from each term's power, multiplies the resulting bases, then raises to the common exponent.
    /// Examples: a^2 * b^2 → (a*b)^2, a^2 * b^-2 → (a/b)^2, 2^x * 3^x → 6^x.
    /// Use to consolidate like exponents before taking a root, or to factor a common power out of a product.</summary>
    let gatherProductPowers x = 
        match Expression.simplifyLite x with //collapse any nested products
        | Product ls -> //only for products
            //As before, split by qualifed
            let qualify, rest =
                ls
                |> List.partition (function
                    | Id (Power _, _)
                    | Power _ -> true
                    | _ -> false)

            //Of those that qualify, this time group by their exponents. Ignoring signs.
            let grouped =
                qualify
                |> List.groupBy (function
                    | Id (Power (_,x), _)
                    | Power(_,x) -> dropNegativeCoefficient x
                    | y -> y)

            //divide the powers through by the common exponent as we're taking it outside of the product 
            let groupedProduct =
                [ for (exponent, exprs) in grouped do
                    let v =
                        exprs
                        |> List.map (function
                            | Power(x, p) -> x ** (p / exponent)
                            | Id(Power(x, p), strtag) -> Id(x ** (p / exponent), strtag)
                            | _ -> Operators.undefined) //unreachable by partition def
                        |> Product
                    yield v ** exponent] 
            match rest with 
            | [] -> Product groupedProduct 
            | _ -> Product (groupedProduct @ rest)
        | x -> x

/// <summary>Radical expression surgery: splitting fractions under radicals and extracting powers from under radicals.</summary>
module SquareRoot =
    /// <summary>Splits a division inside a square root: sqrt(a/b) → sqrt(a)/sqrt(b).
    /// Also handles negative exponents: sqrt(1/(a/b)) → sqrt(b)/sqrt(a).
    /// Use to separate a compound radical into simpler parts.</summary>
    let splitDivisionInRadical = function
        | Power(Number x, Number n) when n = (1N/2N) && x.Denominator <> 0I -> sqrt (ofBigInteger x.Numerator) / sqrt (ofBigInteger x.Denominator)
        | Power(Divide(a,b), Number n) when n = (1N/2N) && b <> 0Q -> sqrt a / sqrt b
        | Power(Number x, Number n) when n = (-1N/2N) && x.Denominator <> 0I -> sqrt (ofBigInteger x.Denominator) / sqrt (ofBigInteger x.Numerator) 
        | Power(Divide(a,b), Number n) when n = (-1N/2N) && b <> 0Q -> sqrt b/sqrt a
        | x -> x
    /// <summary>Extracts a power from under a radical: sqrt(a^n) → (sqrt(a))^n.
    /// Use to pull the exponent outside the square root for further simplification.</summary>
    let bringPowerOutsideRadical = function
        | Power(Power(a,n), Number m) when m = (1N/2N) -> (sqrt a)**n
        | x -> x 