// Smoke tests for the conservative inequality transformation core.
// Run from the Simple-Symbolics project directory:
// dotnet fsi Lab/inequality-smoke.fsx

#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.65"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "../bin/Release/net8/Simple-Symbolics.dll"

open System
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.Core.Vars
open MathNet.Symbolics.Equations
open MathNet.Symbolics.Solving
open MathNet.Symbolics.Utils
open Prelude.Common

let assertEqual label expected actual =
    if actual <> expected then
        failwithf "%s: expected %A, got %A" label expected actual

let assertThrows<'T when 'T :> exn> label f =
    try
        f ()
        failwithf "%s: expected %s" label typeof<'T>.Name
    with
    | :? 'T -> ()

let positiveScale = (gt x 1Q) * 2Q
assertEqual "positive scale preserves comparison" InEquality.Greater positiveScale.Comparer

let negativeScale = (gt x 1Q) * -2Q
assertEqual "negative scale reverses comparison" InEquality.Lesser negativeScale.Comparer

let positiveY =
    gt x 1Q
    |> assume (gt y 0Q)

let scaledByPositiveY = positiveY * y
assertEqual "known positive symbol preserves comparison" InEquality.Greater scaledByPositiveY.Comparer

let negativeY =
    gt x 1Q
    |> assume (lt y 0Q)

let scaledByNegativeY = negativeY / y
assertEqual "known negative symbol reverses comparison" InEquality.Lesser scaledByNegativeY.Comparer

let positiveFromReversedCondition =
    gt x 1Q
    |> assume (lt 0Q y)

assertEqual
    "reversed condition establishes a positive interval"
    InEquality.Greater
    (positiveFromReversedCondition * y).Comparer

let fixedPositive =
    gtp [ y, InEquality.exactly 5Q ] x 1Q

assertEqual
    "point interval establishes a positive value"
    InEquality.Greater
    (fixedPositive * y).Comparer

let bounded =
    gt x 1Q
    |> assume (gt y 0Q)
    |> assume (leq y 5Q)

let expectedBound =
    InEquality.interval
        (Some(InEquality.Open, 0Q))
        (Some(InEquality.Closed, 5Q))

assertEqual
    "repeated interval assertions intersect"
    expectedBound
    bounded.Assumptions.[y]

assertThrows<ArgumentException> "unknown scale is rejected" (fun () ->
    (gt x 1Q) * y |> ignore)

assertThrows<ArgumentException> "zero scale is rejected" (fun () ->
    (gt x 1Q) * 0Q |> ignore)

assertThrows<ArgumentException> "non-strict nonnegative interval is rejected for scaling" (fun () ->
    let nonnegative =
        gt x 1Q
        |> withIntervals [ y, InEquality.atLeast 0Q ]

    nonnegative * y |> ignore)

assertThrows<ArgumentException> "contradictory intervals are rejected" (fun () ->
    gt x 1Q
    |> withIntervals [
        y, InEquality.greaterThan 0Q
        y, InEquality.atMost 0Q
    ]
    |> ignore)

assertThrows<ArgumentException> "unbounded symbolic relation is rejected" (fun () ->
    gt x 1Q
    |> assume (gt y a)
    |> ignore)

let xBelowBoundedB =
    gt x -100Q
    |> withIntervals [
        b,
        InEquality.interval
            (Some(InEquality.Closed, 0Q))
            (Some(InEquality.Closed, 5Q))
    ]
    |> assume (lt x b)

assertEqual
    "strict symbolic upper relation refines pure symbol"
    (InEquality.lessThan 5Q)
    xBelowBoundedB.Assumptions.[x]

let xLeqBoundedB =
    gt x -100Q
    |> withIntervals [ b, InEquality.atMost 5Q ]
    |> assume (leq x b)

assertEqual
    "non-strict symbolic upper relation preserves closed bound"
    (InEquality.atMost 5Q)
    xLeqBoundedB.Assumptions.[x]

let xAboveBoundedB =
    lt x 100Q
    |> withIntervals [ b, InEquality.atLeast 2Q ]
    |> assume (gt x b)

assertEqual
    "strict symbolic lower relation refines pure symbol"
    (InEquality.greaterThan 2Q)
    xAboveBoundedB.Assumptions.[x]

let predicateAssertion =
    gt x -100Q
    |> withIntervals [ b, InEquality.atMost 5Q ]
    |> assumePredicate (x <. b)

assertEqual
    "Utils predicate assertion refines pure symbol"
    (InEquality.lessThan 5Q)
    predicateAssertion.Assumptions.[x]

let sameSignReciprocal = (gt 4Q 2Q).Reciprocal
assertEqual "same-sign reciprocal reverses comparison" InEquality.Lesser sameSignReciprocal.Comparer

let oppositeSignReciprocal = (lt -1Q 2Q).Reciprocal
assertEqual "opposite-sign reciprocal preserves comparison" InEquality.Lesser oppositeSignReciprocal.Comparer

assertThrows<InvalidOperationException> "unknown reciprocal is rejected" (fun () ->
    (gt x 1Q).Reciprocal |> ignore)

let affinePositive =
    reArrangeInEquality x (lt (2Q * x + 3Q) 9Q)

assertEqual "positive affine coefficient preserves comparison" InEquality.Lesser affinePositive.Comparer
assertEqual "positive affine left" x affinePositive.Left
assertEqual "positive affine right" 3Q affinePositive.Right

let affineNegative =
    reArrangeInEquality x (gt (-2Q * x + 4Q) 0Q)

assertEqual "negative affine coefficient reverses comparison" InEquality.Lesser affineNegative.Comparer
assertEqual "negative affine left" x affineNegative.Left
assertEqual "negative affine right" 2Q affineNegative.Right

let variableOnRight =
    reArrangeInEquality x (lt 1Q (2Q * x + 3Q))

assertEqual "right-side variable flips relation" InEquality.Greater variableOnRight.Comparer
assertEqual "right-side variable left" x variableOnRight.Left
assertEqual "right-side variable right" -1Q variableOnRight.Right

let symbolicCoefficient =
    lt (a * x + 1Q) b
    |> assume (gt a 0Q)
    |> reArrangeInEquality x

assertEqual "known symbolic coefficient preserves comparison" InEquality.Lesser symbolicCoefficient.Comparer
assertEqual "known symbolic coefficient isolates variable" x symbolicCoefficient.Left

let variablesOnBothSides =
    reArrangeInEquality x (lt (2Q * x + 1Q) (x + 4Q))

assertEqual "variables on both sides preserve comparison" InEquality.Lesser variablesOnBothSides.Comparer
assertEqual "variables on both sides isolate variable" x variablesOnBothSides.Left
assertEqual "variables on both sides collect constants" 3Q variablesOnBothSides.Right

let negativeCollectedCoefficient =
    reArrangeInEquality x (gt (x + 1Q) (2Q * x - 3Q))

assertEqual "negative collected coefficient reverses comparison" InEquality.Lesser negativeCollectedCoefficient.Comparer
assertEqual "negative collected coefficient isolates variable" x negativeCollectedCoefficient.Left
assertEqual "negative collected coefficient collects constants" 4Q negativeCollectedCoefficient.Right

let repeatedVariableTerms =
    reArrangeInEquality x (lt (x + 2Q * x) 9Q)

assertEqual "repeated variable terms are collected" 3Q repeatedVariableTerms.Right

let symbolicDifference =
    lt (a * x) (x + b)
    |> assume (gt (a - 1Q) 0Q)
    |> reArrangeInEquality x

assertEqual "asserted symbolic difference preserves comparison" InEquality.Lesser symbolicDifference.Comparer
assertEqual "asserted symbolic difference isolates variable" x symbolicDifference.Left

let positiveDenominator =
    lt ((x + 1Q) / (x - 1Q)) 2Q
    |> assume (gt (x - 1Q) 0Q)
    |> reArrangeInEquality x

assertEqual "positive denominator result comparison" InEquality.Greater positiveDenominator.Comparer
assertEqual "positive denominator isolates variable" x positiveDenominator.Left
assertEqual "positive denominator result" 3Q positiveDenominator.Right

let negativeDenominator =
    lt ((x + 1Q) / (x - 1Q)) 2Q
    |> assume (lt (x - 1Q) 0Q)
    |> reArrangeInEquality x

assertEqual "negative denominator result comparison" InEquality.Lesser negativeDenominator.Comparer
assertEqual "negative denominator isolates variable" x negativeDenominator.Left
assertEqual "negative denominator result" 3Q negativeDenominator.Right

let positiveReciprocal =
    lt (1Q / x) 2Q
    |> assume (gt x 0Q)
    |> reArrangeInEquality x

assertEqual "positive reciprocal result comparison" InEquality.Greater positiveReciprocal.Comparer
assertEqual "positive reciprocal result" (1Q / 2Q) positiveReciprocal.Right

let twoPositiveDenominators =
    lt (1Q / x) (1Q / y)
    |> assume (gt x 0Q)
    |> assume (gt y 0Q)
    |> reArrangeInEquality x

assertEqual "two positive denominators result comparison" InEquality.Greater twoPositiveDenominators.Comparer
assertEqual "two positive denominators result" y twoPositiveDenominators.Right

let positiveRationalCoefficient =
    lt (x / a) b
    |> assume (gt a 0Q)
    |> reArrangeInEquality x

assertEqual "positive rational coefficient comparison" InEquality.Lesser positiveRationalCoefficient.Comparer
assertEqual "positive rational coefficient isolates variable" x positiveRationalCoefficient.Left
assertEqual "positive rational coefficient result" (a * b |> Expression.simplify) positiveRationalCoefficient.Right

let negativeRationalCoefficient =
    lt (x / a) b
    |> assume (lt a 0Q)
    |> reArrangeInEquality x

assertEqual "negative rational coefficient comparison" InEquality.Greater negativeRationalCoefficient.Comparer
assertEqual "negative rational coefficient result" (a * b |> Expression.simplify) negativeRationalCoefficient.Right

let rationalConstant =
    reArrangeInEquality x (lt (x + 1Q / a) b)

assertEqual "rational constant needs no denominator sign" InEquality.Lesser rationalConstant.Comparer
assertEqual "rational constant isolates variable" x rationalConstant.Left
assertEqual "rational constant result" (b - 1Q / a |> Expression.simplify) rationalConstant.Right

let exponential =
    reArrangeInEquality x (lt (exp x) (exp y))

assertEqual "exp is increasing" InEquality.Lesser exponential.Comparer
assertEqual "exp isolates its argument" x exponential.Left
assertEqual "exp result" y exponential.Right

let naturalLog =
    leq (ln x) (ln y)
    |> assume (gt x 0Q)
    |> assume (gt y 0Q)
    |> reArrangeInEquality x

assertEqual "ln is increasing on positive arguments" InEquality.Leq naturalLog.Comparer
assertEqual "ln isolates its argument" x naturalLog.Left
assertEqual "ln result" y naturalLog.Right

let squareRoot =
    gt (sqrt x) (sqrt y)
    |> assume (geq x 0Q)
    |> assume (geq y 0Q)
    |> reArrangeInEquality x

assertEqual "sqrt is increasing on nonnegative arguments" InEquality.Greater squareRoot.Comparer
assertEqual "sqrt isolates its argument" x squareRoot.Left
assertEqual "sqrt result" y squareRoot.Right

let increasingLog =
    lt
        (MathNet.Symbolics.Operators.log a x)
        (MathNet.Symbolics.Operators.log a y)
    |> assume (gt a 1Q)
    |> assume (gt x 0Q)
    |> assume (gt y 0Q)
    |> reArrangeInEquality x

assertEqual "log base above one is increasing" InEquality.Lesser increasingLog.Comparer
assertEqual "increasing log result" y increasingLog.Right

let decreasingLog =
    lt
        (MathNet.Symbolics.Operators.log a x)
        (MathNet.Symbolics.Operators.log a y)
    |> withIntervals [
        a,
        InEquality.interval
            (Some(InEquality.Open, 0Q))
            (Some(InEquality.Open, 1Q))
    ]
    |> assume (gt x 0Q)
    |> assume (gt y 0Q)
    |> reArrangeInEquality x

assertEqual "log base below one is decreasing" InEquality.Greater decreasingLog.Comparer
assertEqual "decreasing log result" y decreasingLog.Right

let nestedMonotonic =
    lt (exp (ln x)) (exp (ln y))
    |> assume (gt x 0Q)
    |> assume (gt y 0Q)
    |> reArrangeInEquality x

assertEqual "nested monotonic functions reduce repeatedly" InEquality.Lesser nestedMonotonic.Comparer
assertEqual "nested monotonic result" y nestedMonotonic.Right

let compoundMonotonicRational =
    let rationalArgument = (x + 1Q) / (x - 1Q)

    lt
        (exp (ln rationalArgument))
        (exp (ln 3Q))
    |> assume (gt rationalArgument 0Q)
    |> assume (gt (x - 1Q) 0Q)
    |> reArrangeInEquality x

assertEqual
    "compound monotonic rational comparison"
    InEquality.Greater
    compoundMonotonicRational.Comparer

assertEqual
    "compound monotonic rational isolates variable"
    x
    compoundMonotonicRational.Left

assertEqual
    "compound monotonic rational result"
    2Q
    compoundMonotonicRational.Right

let multiAssertionCompound =
    let leftArgument = (x + b) / a
    let rightArgument = c

    lt
        (MathNet.Symbolics.Operators.log d leftArgument)
        (MathNet.Symbolics.Operators.log d rightArgument)
    |> withIntervals [
        d,
        InEquality.interval
            (Some(InEquality.Open, 0Q))
            (Some(InEquality.Open, 1Q))
    ]
    |> assume (gt leftArgument 0Q)
    |> assume (gt c 0Q)
    |> assume (gt a 0Q)
    |> reArrangeInEquality x

assertEqual
    "multiple asserted variables reverse decreasing log"
    InEquality.Greater
    multiAssertionCompound.Comparer

assertEqual
    "multiple asserted variables isolate variable"
    x
    multiAssertionCompound.Left

assertEqual
    "multiple asserted variables result"
    (a * c - b |> Expression.simplify)
    (multiAssertionCompound.Right
     |> Algebraic.expand
     |> Expression.simplify)

assertThrows<ArgumentException> "ln without an asserted domain is rejected" (fun () ->
    reArrangeInEquality x (lt (ln x) (ln y)) |> ignore)

assertThrows<ArgumentException> "sqrt without an asserted domain is rejected" (fun () ->
    reArrangeInEquality x (lt (sqrt x) (sqrt y)) |> ignore)

assertThrows<ArgumentException> "log without a known base range is rejected" (fun () ->
    lt
        (MathNet.Symbolics.Operators.log a x)
        (MathNet.Symbolics.Operators.log a y)
    |> assume (gt x 0Q)
    |> assume (gt y 0Q)
    |> reArrangeInEquality x
    |> ignore)

assertThrows<ArgumentException> "unknown denominator sign is rejected" (fun () ->
    reArrangeInEquality x (lt (1Q / x) 2Q) |> ignore)

assertThrows<ArgumentException> "possibly zero denominator is rejected" (fun () ->
    lt (1Q / x) 2Q
    |> assume (geq x 0Q)
    |> reArrangeInEquality x
    |> ignore)

assertThrows<InvalidOperationException> "nonlinear result after clearing denominator is rejected" (fun () ->
    lt (1Q / (x ** 2Q)) 2Q
    |> assume (gt x 0Q)
    |> reArrangeInEquality x
    |> ignore)

assertThrows<ArgumentException> "unknown symbolic coefficient is rejected" (fun () ->
    reArrangeInEquality x (lt (a * x) b) |> ignore)

assertThrows<InvalidOperationException> "cancelled variable is rejected" (fun () ->
    reArrangeInEquality x (lt (x + 1Q) (x + 2Q)) |> ignore)

assertThrows<InvalidOperationException> "nonlinear inequalities are rejected" (fun () ->
    reArrangeInEquality x (lt (x ** 2) 4Q) |> ignore)

printfn "Inequality smoke tests passed."
