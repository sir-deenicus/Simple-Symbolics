module MathNet.Symbolics.Equations

open MathNet.Symbolics
open MathNet.Symbolics.Utils
open MathNet.Numerics
open Prelude.Common
open NumberProperties
open System

type StepTrace(s) =
    let trace = Hashset()
    do trace.Add s |> ignore

    member __.Add e =
        trace.Add(sprintf "$$%s$$" (expressionFormater e)) |> ignore

    member __.Add e =
        trace.Add(sprintf "$$%s$$" (e.ToString())) |> ignore

    member __.Add s = trace.Add(s) |> ignore

    member __.Add(s, asText, parameters) =
        String.Format(s, Seq.toArray parameters |> Array.map (asText >> fun a -> a :> obj))
        |> trace.Add
        |> ignore

    member __.Add(s, parameters) =
        String.Format(s, Seq.toArray parameters) |> trace.Add |> ignore

    member __.Trace = trace
    override __.ToString() = String.concat "\n\n" trace

let stepTracer isverbose iseq fmt current instructions =
    let steps = StepTrace("")
    let nline = if iseq then "\n  " else "  "

    let rec loop cnt current =
        function
        | [] -> current, steps
        | step :: rest ->
            let next =
                match step with
                | Str s ->
                    steps.Add(string cnt + ": " + s)
                    current
                | Op f ->
                    let next = f current

                    steps.Add(
                        string cnt + ": ${0}${1}$\\Longrightarrow {2}$",
                        [ (if isverbose || cnt = 1 then fmt current else space ()); nline; fmt next ]
                    )

                    next
                | Instr(f, s) ->
                    let next = f current

                    steps.Add(
                        string cnt + ": " + s + ":\n\n${0}${1}$\\Longrightarrow {2}$",
                        [ (if isverbose || cnt = 1 then fmt current else space ()); nline; fmt next ]
                    )

                    next

            loop (cnt + 1) next rest

    loop 1 current instructions

let expressionTrace = stepTracer false false fmt

let expressionTracer expr instrs =
    stepTracer false false fmt expr (List.map Op instrs)

//let expressionTracer expr instrs = stepTracer false false fmt expr (List.map Op instrs)
let expressionInstrTracer expr instrs =
    stepTracer false false fmt expr (List.map Instr instrs)

type Expression with
    static member Trace(instrs: _ list, expr: Expression) =
        stepTracer false false fmt expr (List.map Instr instrs)

    static member Trace(instrs: _ list, expr: Expression) =
        stepTracer false false fmt expr (List.map Op instrs)

    member expr.Trace(instrs: _ list) =
        stepTracer false false fmt expr (List.map Op instrs)

    member expr.Trace(instrs: _ list) =
        stepTracer false false fmt expr (List.map Instr instrs)

type Equation(leq: Expression, req: Expression) =
    member __.Definition = leq, req
    member __.Left = leq
    member __.Right = req
    member __.Equalities = [ leq, req; req, leq ]
    member __.Reciprocal = Equation(1 / leq, 1 / req)

    static member ApplyToRight f (eq: Equation) =
        let leq, req = eq.Definition
        Equation(leq, f req)

    static member ApplyToLeft f (eq: Equation) =
        let leq, req = eq.Definition
        Equation(f leq, req)

    static member Apply f (eq: Equation) =
        let leq, req = eq.Definition
        Equation(f leq, f req)

    static member (-)(eq: Equation, expr: Expression) =
        Equation(eq.Left - expr, eq.Right - expr)

    static member (-)(expr: Expression, eq: Equation) =
        Equation(expr - eq.Left, expr - eq.Right)

    static member (+)(eq: Equation, expr: Expression) =
        Equation(eq.Left + expr, eq.Right + expr)

    static member (+)(expr: Expression, eq: Equation) =
        Equation(expr + eq.Left, expr + eq.Right)

    static member (*)(eq: Equation, expr: Expression) =
        Equation(eq.Left * expr, eq.Right * expr)

    static member (*)(expr: Expression, eq: Equation) =
        Equation(expr * eq.Left, expr * eq.Right)

    static member (/)(eq: Equation, expr: Expression) =
        Equation(eq.Left / expr, eq.Right / expr)

    static member (/)(expr: Expression, eq: Equation) =
        Equation(expr / eq.Left, expr / eq.Right)

    //sqrt
    static member Sqrt(e: Equation) = Equation(sqrt e.Left, sqrt e.Right)

    static member Pow(e: Equation, n: Expression) = Equation(e.Left ** n, e.Right ** n)
    static member Pow(e: Equation, n: int) = Equation(e.Left ** n, e.Right ** n)
    override __.ToString() = fmt leq + " = " + fmt req

    override e.Equals(o: obj) =
        match o with
        | :? Equation as e2 -> e.Definition = e2.Definition
        | _ -> false

    override e.GetHashCode() = e.Definition.GetHashCode()

    interface System.IEquatable<Equation> with
        member this.Equals(that: Equation) = this.Definition = that.Definition

module Equation =
    open MathNet.Symbolics
    let swap (eq: Equation) = Equation(swap eq.Definition)
    let right (eq: Equation) = eq.Right
    let left (eq: Equation) = eq.Left
    let toDefinition (eq: Equation) = define eq.Left eq.Right

    let fromDefinition =
        function
        | Definition(left, right, _) -> Equation(left, right)
        | expr -> failwithf "Expected a Definition expression, got %s" (fmt expr)

    let multiplyByDenominators (eq: Equation) =
        let r = eq.Right

        let rdenominators =
            r
            |> List.ofExpressionSum
            |> List.map (fun e -> Rational.denominator e)
            |> Product

        eq * rdenominators

    let distributeMultByDenominators (eq: Equation) =
        let l, r = eq.Left, eq.Right
        let sum = r |> List.ofExpressionSum
        let rdenominators = sum |> List.map (fun e -> Rational.denominator e) |> Product
        let rsum = sum |> List.map (fun e -> e * rdenominators) |> Sum
        Equation(l * rdenominators, rsum)

    ///convenience function that multiplies by denominator of right and left sides of equation and then subtracts right side ex : a/b = c /d -> a * d = b * c -> a * d - b * c = 0
    let multiplyDenominatorsAndSubtract (e: Equation) =
        let e' = e * Rational.denominator e.Right * Rational.denominator e.Left
        e' - e'.Right

    let subtractRHS (e: Equation) = e - e.Right

    let TraceOp = Equation.Apply >> Op

    let Instr (s, f) = Instr(Equation.Apply f, s)

let equationTrace (current: Equation) (instructions: _ list) =
    stepTracer false true string current instructions

let (<=>) a b = Equation(a, b)

let eqApp = Equation.Apply

//==============

module InEquality =
    type Comparer =
        | Lesser
        | Greater
        | Geq
        | Leq

        override t.ToString() =
            match t with
            | Lesser -> "<"
            | Greater -> ">"
            | Leq ->
                match expressionFormat with
                | InfixFormat -> " ≤ "
                | _ -> " \\leq "
            | Geq ->
                match expressionFormat with
                | InfixFormat -> " ≥ "
                | _ -> " \\geq "

    let flipComparer =
        function
        | Lesser -> Greater
        | Greater -> Lesser
        | Leq -> Geq
        | Geq -> Leq

    type Boundary =
        | Open
        | Closed

    type Interval =
        private
        | Interval of lower: (Boundary * Expression) option * upper: (Boundary * Expression) option

        member interval.Lower =
            let (Interval(lower, _)) = interval
            lower

        member interval.Upper =
            let (Interval(_, upper)) = interval
            upper

    type internal StrictSign =
        | Positive
        | Negative

    let private endpointValue argumentName (_, expression) =
        match expression with
        | Number value -> value
        | _ -> invalidArg argumentName "Interval endpoints must be rational number literals."

    let interval lower upper =
        let lowerValue = Option.map (endpointValue "lower") lower
        let upperValue = Option.map (endpointValue "upper") upper

        match lower, upper, lowerValue, upperValue with
        | Some(lowerBoundary, _), Some(upperBoundary, _), Some lowerNumber, Some upperNumber when
            lowerNumber > upperNumber
            || (lowerNumber = upperNumber && (lowerBoundary = Open || upperBoundary = Open))
            ->
            invalidArg "upper" "The interval is empty."
        | _ -> Interval(lower, upper)

    let greaterThan value = interval (Some(Open, value)) None
    let atLeast value = interval (Some(Closed, value)) None
    let lessThan value = interval None (Some(Open, value))
    let atMost value = interval None (Some(Closed, value))

    let exactly value =
        interval (Some(Closed, value)) (Some(Closed, value))

    let private stricterBoundary left right =
        match left, right with
        | Open, _
        | _, Open -> Open
        | Closed, Closed -> Closed

    let intersect (left: Interval) (right: Interval) =
        let strongerLower leftBound rightBound =
            match leftBound, rightBound with
            | None, bound
            | bound, None -> bound
            | Some(leftBoundary, leftValue), Some(rightBoundary, rightValue) ->
                let comparison =
                    compare
                        (endpointValue "left" (leftBoundary, leftValue))
                        (endpointValue "right" (rightBoundary, rightValue))

                if comparison > 0 then
                    leftBound
                elif comparison < 0 then
                    rightBound
                else
                    Some(stricterBoundary leftBoundary rightBoundary, leftValue)

        let strongerUpper leftBound rightBound =
            match leftBound, rightBound with
            | None, bound
            | bound, None -> bound
            | Some(leftBoundary, leftValue), Some(rightBoundary, rightValue) ->
                let comparison =
                    compare
                        (endpointValue "left" (leftBoundary, leftValue))
                        (endpointValue "right" (rightBoundary, rightValue))

                if comparison < 0 then
                    leftBound
                elif comparison > 0 then
                    rightBound
                else
                    Some(stricterBoundary leftBoundary rightBoundary, leftValue)

        interval (strongerLower left.Lower right.Lower) (strongerUpper left.Upper right.Upper)

    let private inferredBoundary comparer sourceBoundary =
        match comparer, sourceBoundary with
        | Lesser, _
        | Greater, _
        | _, Open -> Open
        | Leq, Closed
        | Geq, Closed -> Closed

    let private lowerFromKnownBound comparer (knownInterval: Interval) =
        knownInterval.Lower
        |> Option.map (fun (boundary, value) ->
            interval (Some(inferredBoundary comparer boundary, value)) None)

    let private upperFromKnownBound comparer (knownInterval: Interval) =
        knownInterval.Upper
        |> Option.map (fun (boundary, value) ->
            interval None (Some(inferredBoundary comparer boundary, value)))

    let internal relationImpliedIntervals
        (assumptions: Dict<Expression, Interval>)
        comparer
        left
        right
        =
        let leftFromRight =
            assumptions.TryFind right
            |> Option.bind (fun rightInterval ->
                match comparer with
                | Lesser
                | Leq -> upperFromKnownBound comparer rightInterval
                | Greater
                | Geq -> lowerFromKnownBound comparer rightInterval)
            |> Option.map (fun interval -> left, interval)

        let rightFromLeft =
            assumptions.TryFind left
            |> Option.bind (fun leftInterval ->
                match comparer with
                | Lesser
                | Leq -> lowerFromKnownBound comparer leftInterval
                | Greater
                | Geq -> upperFromKnownBound comparer leftInterval)
            |> Option.map (fun interval -> right, interval)

        [ leftFromRight; rightFromLeft ] |> List.choose id

    let internal copyAssumptions (assumptions: Dict<Expression, Interval>) =
        Dict.ofSeq
            [ for KeyValue(key, value) in assumptions do
                  key, value ]

    let internal addAssumption (assumptions: Dict<Expression, Interval>) expression interval =
        match assumptions.TryFind expression with
        | Some existing -> assumptions.[expression] <- intersect existing interval
        | None -> assumptions.Add(expression, interval)

    let internal literalBound comparer left right =
        let boundInterval comparer bound =
            match comparer with
            | Greater -> greaterThan bound
            | Geq -> atLeast bound
            | Lesser -> lessThan bound
            | Leq -> atMost bound

        match left, right with
        | expression, (Number _ as bound) when not (Expression.isNumber expression) ->
            Some(expression, boundInterval comparer bound)
        | (Number _ as bound), expression when not (Expression.isNumber expression) ->
            Some(expression, boundInterval (flipComparer comparer) bound)
        | _ -> None

    let private intervalStrictSign (interval: Interval) =
        match interval.Lower, interval.Upper with
        | Some(boundary, Number value), _ when value > 0N || (value = 0N && boundary = Open) -> Some Positive
        | _, Some(boundary, Number value) when value < 0N || (value = 0N && boundary = Open) -> Some Negative
        | _ -> None

    let internal intervalNonnegative (interval: Interval) =
        match interval.Lower with
        | Some(_, Number value) when value >= 0N -> true
        | _ -> false

    let rec internal strictSign (assumptions: Dict<Expression, Interval>) expr =
        if Expression.isNumber expr then
            match expr.ToFloat() with
            | Some value when value > 0. -> Some Positive
            | Some value when value < 0. -> Some Negative
            | _ -> None
        elif NumberProperties.Expression.isStrictlyPositiveLiteral expr then
            Some Positive
        else
            match assumptions.TryFind expr |> Option.bind intervalStrictSign with
            | Some _ as sign -> sign
            | None ->
                match expr with
                | Product factors ->
                    let combine current factor =
                        match current, strictSign assumptions factor with
                        | Some sign, Some Positive -> Some sign
                        | Some Positive, Some Negative -> Some Negative
                        | Some Negative, Some Negative -> Some Positive
                        | _ -> None

                    List.fold combine (Some Positive) factors
                | Power(baseExpression, Number exponent) when exponent.IsInteger ->
                    match strictSign assumptions baseExpression with
                    | Some _ when exponent.Numerator % 2I = 0I -> Some Positive
                    | sign -> sign
                | Power(baseExpression, Number _) when strictSign assumptions baseExpression = Some Positive ->
                    Some Positive
                | _ -> None

    let internal isStrictlyPositive assumptions expr =
        strictSign assumptions expr = Some Positive

    let internal isNonnegative (assumptions: Dict<Expression, Interval>) expr =
        if Expression.isNumber expr then
            match expr.ToFloat() with
            | Some value -> value >= 0.
            | None -> false
        else
            match assumptions.TryFind expr with
            | Some interval -> intervalNonnegative interval
            | None -> false

    let internal logBaseIsIncreasing (assumptions: Dict<Expression, Interval>) baseExpression =
        let aboveOne (interval: Interval) =
            match interval.Lower with
            | Some(boundary, Number value) -> value > 1N || (value = 1N && boundary = Open)
            | _ -> false

        let belowOne (interval: Interval) =
            match interval.Upper with
            | Some(boundary, Number value) -> value < 1N || (value = 1N && boundary = Open)
            | _ -> false

        if Expression.isNumber baseExpression then
            match baseExpression.ToFloat() with
            | Some value when value > 1. -> Some true
            | Some value when value > 0. && value < 1. -> Some false
            | _ -> None
        else
            match assumptions.TryFind baseExpression with
            | Some interval when aboveOne interval -> Some true
            | Some interval when intervalStrictSign interval = Some Positive && belowOne interval -> Some false
            | _ -> None

    let internal comparisonAfterScaling assumptions comparer expr =
        match strictSign assumptions expr with
        | Some Negative -> flipComparer comparer
        | Some Positive -> comparer
        | None ->
            invalidArg
                "expr"
                "An inequality can only be multiplied or divided by an expression with a known strict sign."

    let internal formatAssumption (expression: Expression) (interval: Interval) =
        let expressionText = expression.ToFormattedString()

        let comparison =
            function
            | Open -> Comparer.Lesser
            | Closed -> Comparer.Leq

        match interval.Lower, interval.Upper with
        | Some(Closed, lower), Some(Closed, upper) when lower = upper ->
            expressionText + " = " + lower.ToFormattedString()
        | Some(lowerBoundary, lower), Some(upperBoundary, upper) ->
            lower.ToFormattedString()
            + string (comparison lowerBoundary)
            + expressionText
            + string (comparison upperBoundary)
            + upper.ToFormattedString()
        | Some(boundary, lower), None -> lower.ToFormattedString() + string (comparison boundary) + expressionText
        | None, Some(boundary, upper) -> expressionText + string (comparison boundary) + upper.ToFormattedString()
        | None, None -> expressionText + " is real"


type InEquality
    (
        comparer: InEquality.Comparer,
        leq: Expression,
        req: Expression,
        ?existingAssumptions: Dict<Expression, InEquality.Interval>
    ) =

    let assumptions =
        defaultArg existingAssumptions (Dict<Expression, InEquality.Interval>())

    member __.Left = leq
    member __.Right = req
    member __.Comparer = comparer
    member __.Assumptions = assumptions

    member __.Reciprocal =
        let comparer' =
            match InEquality.strictSign assumptions leq, InEquality.strictSign assumptions req with
            | Some leftSign, Some rightSign when leftSign = rightSign -> InEquality.flipComparer comparer
            | Some _, Some _ -> comparer
            | _ -> invalidOp "Cannot take the reciprocal of an inequality unless both sides have known strict signs."

        InEquality(comparer', 1 / leq, 1 / req, existingAssumptions = InEquality.copyAssumptions assumptions)

    override __.ToString() =
        let relation = leq.ToFormattedString() + string comparer + req.ToFormattedString()

        let assumptionText =
            [ for KeyValue(expression, interval) in assumptions -> InEquality.formatAssumption expression interval ]

        match assumptionText with
        | [] -> relation
        | _ -> relation + newline () + String.concat (newline ()) assumptionText

    member i.Flip() =
        i.OfExpr(InEquality.flipComparer comparer, req, leq)

    member eq.Assume(intervals: seq<Expression * InEquality.Interval>) =
        let refined = InEquality.copyAssumptions assumptions

        for expression, interval in intervals do
            InEquality.addAssumption refined expression interval

        InEquality(comparer, leq, req, existingAssumptions = refined)

    member eq.Assume(expression: Expression, interval: InEquality.Interval) =
        eq.Assume(Seq.singleton (expression, interval))

    member eq.Assume(condition: InEquality) =
        let left, right = condition.Left, condition.Right

        let assignments =
            match InEquality.literalBound condition.Comparer left right with
            | Some assignment -> [ assignment ]
            | None when not (Expression.isNumber left) && not (Expression.isNumber right) ->
                match InEquality.relationImpliedIntervals assumptions condition.Comparer left right with
                | [] ->
                    invalidArg
                        "condition"
                        "An asserted symbolic relation needs a known interval bound on the other side."
                | assignments -> assignments
            | None ->
                invalidArg
                    "condition"
                    "An asserted inequality must compare an expression with a rational number literal."

        eq.Assume(assignments)

    member eq.Assume(condition: Expression) =
        match InEquality.TryFromPredicate condition with
        | Some (condition: InEquality) -> eq.Assume(condition)
        | None ->
            invalidArg
                "condition"
                "An asserted predicate expression must be <, <=, >, or >=."

    member internal eq.OfExpr(l, r) =
        InEquality(eq.Comparer, l, r, existingAssumptions = InEquality.copyAssumptions eq.Assumptions)

    member internal eq.OfExpr(comparer, l, r) =
        InEquality(comparer, l, r, existingAssumptions = InEquality.copyAssumptions eq.Assumptions)

    static member (*)(eq: InEquality, expr: Expression) =
        let comparer = InEquality.comparisonAfterScaling eq.Assumptions eq.Comparer expr

        eq.OfExpr(comparer, eq.Left * expr, eq.Right * expr)

    static member (+)(eq: InEquality, expr: Expression) =
        eq.OfExpr(eq.Left + expr, eq.Right + expr)

    static member (-)(eq: InEquality, expr: Expression) =
        eq.OfExpr(eq.Left - expr, eq.Right - expr)

    static member (/)(eq: InEquality, expr: Expression) =
        let comparer = InEquality.comparisonAfterScaling eq.Assumptions eq.Comparer expr

        eq.OfExpr(comparer, eq.Left / expr, eq.Right / expr)

    static member TryFromPredicate(condition: Expression) =
        match condition with
        | FunctionN(LessThan, [ left; right ]) -> Some(InEquality(InEquality.Lesser, left, right))
        | FunctionN(LessThanOrEqual, [ left; right ]) -> Some(InEquality(InEquality.Leq, left, right))
        | FunctionN(GreaterThan, [ left; right ]) -> Some(InEquality(InEquality.Greater, left, right))
        | FunctionN(GreaterThanOrEqual, [ left; right ]) -> Some(InEquality(InEquality.Geq, left, right))
        | _ -> None

    static member FromPredicate(condition: Expression) =
        match InEquality.TryFromPredicate condition with
        | Some inequality -> inequality
        | None ->
            invalidArg
                "condition"
                "A predicate expression must be <, <=, >, or >=."

let leq a b =
    InEquality(InEquality.Comparer.Leq, a, b)

let leqp (assumptions: seq<Expression * InEquality.Interval>) a b =
    InEquality(InEquality.Comparer.Leq, a, b).Assume assumptions

let geq a b =
    InEquality(InEquality.Comparer.Geq, a, b)

let geqp (assumptions: seq<Expression * InEquality.Interval>) a b =
    InEquality(InEquality.Comparer.Geq, a, b).Assume assumptions

let lt a b =
    InEquality(InEquality.Comparer.Lesser, a, b)

let ltp (assumptions: seq<Expression * InEquality.Interval>) a b =
    InEquality(InEquality.Comparer.Lesser, a, b).Assume assumptions

let gt a b =
    InEquality(InEquality.Comparer.Greater, a, b)

let gtp (assumptions: seq<Expression * InEquality.Interval>) a b =
    InEquality(InEquality.Comparer.Greater, a, b).Assume assumptions

let assume (condition: InEquality) (inequality: InEquality) = inequality.Assume condition

let assumePredicate (condition: Expression) (inequality: InEquality) =
    inequality.Assume condition

let withIntervals (intervals: seq<Expression * InEquality.Interval>) (inequality: InEquality) =
    inequality.Assume intervals

type internal AssumptionSet =
    { Intervals: Dict<Expression, InEquality.Interval>
      NotEquals: System.Collections.Generic.IReadOnlySet<Expression * Expression> }

let internal parseAssumptions (assumptions: Expression list) =
    let intervals = Dict<Expression, InEquality.Interval>()
    let notEquals = System.Collections.Generic.HashSet<Expression * Expression>()
    let isReal = Operators.symbol "isReal"

    for proposition in assumptions do
        match proposition with
        | Number value when value = 0N ->
            invalidArg "assumptions" "The assumptions are inconsistent because they contain false."
        | IsFunctionExprNameOnly(name, expression) when name = isReal ->
            InEquality.addAssumption intervals expression (InEquality.interval None None)
        | FunctionN(NotEqual, [ left; right ]) ->
            if left = right then
                invalidArg "assumptions" "The assumptions are inconsistent because they exclude an identical value."

            notEquals.Add(left, right) |> ignore
            notEquals.Add(right, left) |> ignore
        | _ ->
            match InEquality.TryFromPredicate proposition with
            | Some condition ->
                match InEquality.literalBound condition.Comparer condition.Left condition.Right with
                | Some(expression, interval) -> InEquality.addAssumption intervals expression interval
                | None -> ()
            | None -> ()

    for KeyValue(expression, interval) in intervals do
        match interval.Lower, interval.Upper with
        | Some(InEquality.Closed, (Number _ as lower)), Some(InEquality.Closed, (Number _ as upper))
            when lower = upper && notEquals.Contains(expression, lower) ->
            invalidArg "assumptions" "The assumptions are inconsistent because an exact value is also excluded."
        | _ -> ()

    { Intervals = intervals; NotEquals = notEquals }

let internal assumptionIntervals (assumptions: Expression list) =
    (parseAssumptions assumptions).Intervals

let internal realDomainLookup (intervals: Dict<Expression, InEquality.Interval>) expr =
    match intervals.TryFind expr with
    | Some interval when InEquality.intervalNonnegative interval ->
        NumberProperties.Expression.NonNegativeReal
    | Some _ -> NumberProperties.Expression.Real
    | None -> NumberProperties.Expression.Unknown
