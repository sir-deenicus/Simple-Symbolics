namespace MathNet.Symbolics

open Prelude.Common
open Core
open MathNet.Numerics

/// <summary>Rational expression surgery: reciprocal and cancellation of common factors in divisions.
/// Augments the main Rational module from Core.fs with additional fine-grained manipulations.</summary>
module Rational =
    /// <summary>Computes the reciprocal of an expression: 1/(n/d) → d/n.</summary>
    let reciprocal e = 
        Rational.denominator e / Rational.numerator e 

    /// <summary>Cancels out common variable factors between numerator and denominator in a product.
    /// Identifies variables appearing as both positive and negative powers and removes them from both sides.
    /// Use to simplify a division expression by eliminating shared variable factors.</summary>
    let cancelDivision =
        /// <summary>Extracts variables from negative-power expressions (denominator side).</summary>
        let getNegProducts =
            function
            | Power(Identifier(Symbol _) as v, _) -> [ v ]
            | Power(Product l, _) -> List.filter Expression.isVariable l
            | _ -> []

        /// <summary>Extracts variables from positive-power expressions (numerator side).</summary>
        let getPosProducts =
            function
            | Identifier(Symbol _) as v -> [ v ]
            | Product _ as p ->
                p
                |> Expression.simplifyLite
                |> Structure.toList
                |> List.filter Expression.isVariable
            | _ -> []

        /// <summary>Filters out cancelled variables from a product term, replacing them with 1.</summary>
        let filterProducts f =
            function
            | Identifier(Symbol _) as v ->
                if f v then v
                else 1Q
            | Power(Identifier(Symbol _) as v, _) as p ->
                if f v then p
                else 1Q
            | Power(Product l, n) -> Power(Product(List.filter f l), n)
            | Product _ as p ->
                p
                |> Expression.simplifyLite
                |> Structure.toList
                |> List.filter f
                |> Product
            | e -> e

        function
        | Product l ->
            let negs, others = List.partition Expression.isNegativePower l
            let cancelset = List.collect getNegProducts negs |> Hashset
            let posset = List.collect (getPosProducts) others
            cancelset.IntersectWith posset
            Product(List.map (filterProducts (cancelset.Contains >> not)) l)
        | f -> f


/// <summary>Algebraic expression surgery: factoring common terms out of sums, consolidating by shared variables, and intersecting products.
/// Fine-grained tools for step-by-step algebraic manipulation without a black-box "simplify".</summary>
module Algebraic =
    open Core
    open NumberProperties

    /// <summary>Groups sum terms that contain a given variable, factoring out the variable.
    /// Example: a*x + b*x + c → x*(a + b) + c.
    /// Use when you want to isolate the coefficient of a specific variable in a sum.</summary>
    let groupInSumWith var expr =
        match expr with
        | Sum l -> 
            let haves, nots = List.partition (Expression.contains var) l
            Product[var; haves |> List.sumBy (fun x -> x/var)] + Sum nots
        | f -> f
 
    /// <summary>Factors out a common divisor from a subset of a sum's terms.
    /// Uses pairwise division to detect common factors, then chooses one via `chooser` and factors it out.
    /// Example: a*b + a*c + d → a*(b + c) + d.
    /// Use when you want to pull out a common algebraic factor without fully factoring.</summary>
    let consolidateSumsBy chooser = function
        | Sum l as s ->
            let exprlist = List.toArray l

            let divides =
                [| for i in 0..exprlist.Length - 2 do
                       for j in i + 1..exprlist.Length - 1 do
                           let d = (exprlist.[i] / exprlist.[j])

                           let xr =
                               exprlist.[i] / Rational.numerator d
                               |> abs
                               |> Expression.cancelAbs
                           if xr <> 1Q then yield xr |]
                |> Hashset
                |> Seq.toArray
            if divides.Length = 0 then s 
            else
                let divisor = chooser divides

                let divisibles, undivisible =
                    exprlist
                    |> Array.groupBy (fun x -> Rational.denominator (x / divisor) = 1Q)
                    |> Array.partition fst

                let divided = 
                    divisibles.[0]
                    |> snd
                    |> Array.map (fun x -> x / divisor)
                    |> List.ofArray
                    |> Sum
                let nondivisibles = if undivisible.Length = 0 then 0Q else Sum (List.ofArray (snd undivisible.[0])) 
                divisor * divided + nondivisibles            
        | x -> x

    /// <summary>Consolidates sums by extracting a common factor, automatically choosing the widest (most structured) divisor.
    /// Same as consolidateSumsBy with Structure.width as the default chooser.
    /// Example: a*b + a*c → a*(b + c).</summary>
    let consolidateSums = consolidateSumsBy (Array.maxBy Structure.width)

    /// <summary>Intersects all terms in a sum to find common factors and a common numeric coefficient.
    /// Iterates through the terms, building the intersection of their product children, and computing
    /// the greatest common measure of any numeric coefficients.
    /// Returns (listOfCommonFactors, commonNumericCoefficient).
    /// Used internally by consolidateSums2.</summary>
    let intersectAll l =
        /// <summary>Extracts the absolute numeric coefficient from a product or number expression.</summary>
        let getNumber =
            function
            | Product(Number n :: _) -> abs n
            | Number n -> abs n
            | _ -> 1N

        let curset = Hashset(List.head l |> Structure.listOfProduct)

        /// <summary>Recursively intersects terms, tracking the common numeric measure in cnum.</summary>
        let rec loop (cnum : BigRational) =
            function
            | Product ps :: rest ->
                let num' =
                    if cnum = 1N then 1N
                    elif not cnum.IsInteger then
                        if getNumber (Product ps) = cnum then cnum
                        else 1N
                    else greatestCommonMeasure (getNumber (Product ps)) cnum
                curset.IntersectWith ps
                if curset.Count = 0 && num' = 1N then [], 1N
                else loop num' rest
            | Number n :: rest when cnum <> 1N ->
                let num' =
                    if not cnum.IsInteger then
                        if n = cnum then cnum
                        else 1N
                    else greatestCommonMeasure n cnum
                if curset.Count = 0 && num' = 1N then [], 1N
                else loop num' rest
            | f :: rest ->
                curset.IntersectWith [ f ]
                if curset.Count = 0 then [], 1N
                else loop 1N rest
            | [] -> Seq.toList curset, cnum
        loop (getNumber (List.head l)) (List.tail l)

    /// <summary>Alternate factoring strategy: uses intersectAll to find common factors and a gcd coefficient,
    /// then factors them out, expanding the remainder. Handles pure numeric gcd, single-factor, and multi-factor cases.
    /// Example: 2*a + 2*b → 2*(a + b), a*b + a*c → a*(b + c).</summary>
    let consolidateSums2 =
        function
        | Sum l as s ->
            match intersectAll l with
            | [], n ->
                if n <> 1N then
                    let p = Expression.FromRational n
                    Product [ p; s / p |> Algebraic.expand ]
                else s
            | [ Number _ ], n ->
                if n = 1N then s
                else
                    let p = Number n
                    Product [ p; s / p |> Algebraic.expand ]
            | [ factor ], n ->
                let p =
                    if n = 1N then factor
                    else Product [ Number n; factor ]
                Product [ p; s / p |> Algebraic.expand ]
            | product, n ->
                let p =
                    Product
                        (if n = 1N then product
                         else
                             Number n
                             :: (List.filter
                                     (Expression.isRationalNumber >> not)
                                     product))
                Product [ p ; s / p |> Algebraic.expand ]
        | f -> f

    /// <summary>Simpler version of intersectAll: finds common factors across sum terms without computing numeric gcd.
    /// Builds the intersection of product children across all terms.
    /// Use when you only care about common variable factors, not numeric coefficients.</summary>
    let intersectAllSimple l =
         let curset = Hashset(List.head l |> Structure.listOfProduct) 
         let rec loop = function
                | Product ps::rest ->
                    curset.IntersectWith ps
                    if curset.Count = 0 then [] else loop rest
                | f::rest -> 
                    curset.IntersectWith [f]
                    if curset.Count = 0 then [] else loop rest
                | [] -> Seq.toList curset
         loop (List.tail l)

    /// <summary>Generic factoring helper: uses intersectAllSimple to find common factors, then applies a function `f` (usually expand) to the divided sum.</summary>
    let internal consolidateSumsSimpleGen f = 
        function
        | Sum l as s -> 
            match intersectAllSimple l with
            | [] -> s
            | [factor] ->  
                Product[factor ; f factor s ]
            | product -> 
                let p = Product product
                Product[p ; f p s ] 
        | f -> f

    /// <summary>Simplifies a sum by extracting common variable factors and expanding the remainder.
    /// Example: a*b + a*c → a*(b + c).
    /// Unlike consolidateSums, uses intersectAllSimple (no numeric gcd) and always expands the quotient.</summary>
    let consolidateSumsSimple =
        consolidateSumsSimpleGen (fun p s -> Algebraic.expand (s / p))


    //let consolidateSumsSimple2 = consolidateSumsSimpleGen Expression.groupInSumWith
     
