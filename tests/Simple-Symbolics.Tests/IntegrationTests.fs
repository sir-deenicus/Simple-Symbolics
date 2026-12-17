module SimpleSymbolics.Tests.IntegrationTests

open System
open System.Numerics
open Expecto
open FsCheck.FSharp
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Utils
open MathNet.Symbolics.Integration

let private x, t, a, mSym = symbol "x", symbol "t", symbol "a", symbol "m"

/// The atoms of the backbone property for integration variable v and parameter p.
let private backboneAtoms (v: Expression) (p: Expression) =
    // abs(ln(1)) is a closed zero; the operators would fold it to 0, so it is built with constructors.
    let closedZero = Function(Abs, Function(Ln, 1Q))
    [ v ** -1Q; v ** 2Q; v ** (1Q / 2Q)
      abs v
      exp (v ** 2Q)
      v ** v
      (v + 1Q) ** v
      v ** p
      (2Q * v + 1Q) ** p
      (p ** 2Q * v) ** (1Q / 2Q)
      1Q / ((p - v ** 2Q) ** 2Q + 1Q) ]
    @ [ for m in [ 1Q; 2Q ] do
            for b in [ 0Q; 1Q ] -> Function(Log, m * v + b) ]
    @ [ for c in [ 1Q; 4Q; v; closedZero ] -> 1Q / ((v + 1Q) ** 2Q + c) ]

type private ParamKind =
    | NoParam
    | PositiveSquareParam
    | ExpBaseParam

type private TableEntry =
    { Name: string
      Param: ParamKind
      Build: Expression -> Expression -> Expression
      /// Independently stated connected real domain components in u (from OpenStax Appendix A),
      /// given as open intervals (lo, hi) parameterized by concrete positive |a|.
      Components: float -> (float * float) list }

let private entry name param build components =
    { Name = name; Param = param; Build = build; Components = components }

let private noParam name build components =
    entry name NoParam (fun u _ -> build u) (fun _ -> components)

let private trigCosDomain = [ (-1.2, -0.2); (0.2, 1.2); (1.9, 4.3) ]
let private trigSinDomain = [ (-2.8, -0.35); (0.35, 2.8) ]
let private nonzeroRealDomain = [ (-2.5, -0.3); (0.3, 2.5) ]
let private allRealDomain = [ (-2.0, 2.0) ]
let private positiveRealDomain = [ (0.25, 3.0) ]

/// Complete catalog of Families 1-5 from OpenStax Appendix A plus bare radicals,
/// with connected real domain components stated independently of the implementation.
let private tableCatalog : TableEntry list =
    [ // Family 1: powers and exponentials
      noParam "1/u" (fun u -> u ** -1Q) nonzeroRealDomain
      noParam "u^2" (fun u -> u ** 2Q) allRealDomain
      noParam "u^(-2)" (fun u -> u ** -2Q) nonzeroRealDomain
      noParam "u^(1/2)" (fun u -> u ** (1Q / 2Q)) positiveRealDomain
      entry "a^u" ExpBaseParam (fun u p -> p ** u) (fun _ -> allRealDomain)
      // Family 2: unary functions and reciprocal spellings
      noParam "exp(u)" exp allRealDomain
      noParam "ln(u)" (fun u -> Function(Ln, u)) positiveRealDomain
      noParam "log10(u)" (fun u -> Function(Log, u)) positiveRealDomain
      noParam "sin(u)" sin allRealDomain
      noParam "cos(u)" cos allRealDomain
      noParam "tan(u)" tan trigCosDomain
      noParam "1/cot(u)" (fun u -> Function(Cot, u) ** -1Q) trigCosDomain
      noParam "cot(u)" (fun u -> Function(Cot, u)) trigSinDomain
      noParam "1/tan(u)" (fun u -> tan u ** -1Q) trigSinDomain
      noParam "sec(u)" (fun u -> Function(Sec, u)) trigCosDomain
      noParam "1/cos(u)" (fun u -> cos u ** -1Q) trigCosDomain
      noParam "csc(u)" (fun u -> Function(Csc, u)) trigSinDomain
      noParam "1/sin(u)" (fun u -> sin u ** -1Q) trigSinDomain
      noParam "sinh(u)" (fun u -> Function(Sinh, u)) allRealDomain
      noParam "cosh(u)" (fun u -> Function(Cosh, u)) allRealDomain
      noParam "tanh(u)" (fun u -> Function(Tanh, u)) allRealDomain
      noParam "coth(u)" (fun u -> Function(Coth, u)) nonzeroRealDomain
      noParam "sech(u)" (fun u -> Function(Sech, u)) allRealDomain
      noParam "1/cosh(u)" (fun u -> Function(Cosh, u) ** -1Q) allRealDomain
      noParam "csch(u)" (fun u -> Function(Csch, u)) nonzeroRealDomain
      noParam "1/sinh(u)" (fun u -> Function(Sinh, u) ** -1Q) nonzeroRealDomain
      noParam "asin(u)" (fun u -> Function(Asin, u)) [ (-0.85, 0.85) ]
      noParam "acos(u)" (fun u -> Function(Acos, u)) [ (-0.85, 0.85) ]
      noParam "atan(u)" (fun u -> Function(Atan, u)) allRealDomain
      noParam "acot(u)" (fun u -> Function(Acot, u)) nonzeroRealDomain
      noParam "asec(u)" (fun u -> Function(Asec, u)) [ (-3.0, -1.25); (1.25, 3.0) ]
      noParam "acsc(u)" (fun u -> Function(Acsc, u)) [ (-3.0, -1.25); (1.25, 3.0) ]
      // Family 3: squared trig/hyperbolic and reciprocal spellings
      noParam "sec(u)^2" (fun u -> Function(Sec, u) ** 2Q) trigCosDomain
      noParam "1/cos(u)^2" (fun u -> cos u ** -2Q) trigCosDomain
      noParam "csc(u)^2" (fun u -> Function(Csc, u) ** 2Q) trigSinDomain
      noParam "1/sin(u)^2" (fun u -> sin u ** -2Q) trigSinDomain
      noParam "sin(u)^2" (fun u -> sin u ** 2Q) allRealDomain
      noParam "cos(u)^2" (fun u -> cos u ** 2Q) allRealDomain
      noParam "tan(u)^2" (fun u -> tan u ** 2Q) trigCosDomain
      noParam "cot(u)^2" (fun u -> Function(Cot, u) ** 2Q) trigSinDomain
      noParam "sech(u)^2" (fun u -> Function(Sech, u) ** 2Q) allRealDomain
      noParam "1/cosh(u)^2" (fun u -> Function(Cosh, u) ** -2Q) allRealDomain
      noParam "csch(u)^2" (fun u -> Function(Csch, u) ** 2Q) nonzeroRealDomain
      noParam "1/sinh(u)^2" (fun u -> Function(Sinh, u) ** -2Q) nonzeroRealDomain
      // Family 4: two-factor trig/hyperbolic products and reciprocal spellings
      noParam "sec(u)*tan(u)" (fun u -> Function(Sec, u) * tan u) trigCosDomain
      noParam "sin(u)/cos(u)^2" (fun u -> sin u / (cos u ** 2Q)) trigCosDomain
      noParam "csc(u)*cot(u)" (fun u -> Function(Csc, u) * Function(Cot, u)) trigSinDomain
      noParam "cos(u)/sin(u)^2" (fun u -> cos u / (sin u ** 2Q)) trigSinDomain
      noParam "sech(u)*tanh(u)" (fun u -> Function(Sech, u) * Function(Tanh, u)) allRealDomain
      noParam "sinh(u)/cosh(u)^2" (fun u -> Function(Sinh, u) / (Function(Cosh, u) ** 2Q)) allRealDomain
      noParam "csch(u)*coth(u)" (fun u -> Function(Csch, u) * Function(Coth, u)) nonzeroRealDomain
      noParam "cosh(u)/sinh(u)^2" (fun u -> Function(Cosh, u) / (Function(Sinh, u) ** 2Q)) nonzeroRealDomain
      noParam "sin(u)/cos(u)" (fun u -> sin u / cos u) trigCosDomain
      noParam "cos(u)/sin(u)" (fun u -> cos u / sin u) trigSinDomain
      // Family 5: quadratic and radical primitives
      entry "1/(a^2 + u^2)" PositiveSquareParam (fun u p -> 1Q / (p ** 2Q + u ** 2Q)) (fun _ -> allRealDomain)
      entry "1/(-(a^2 + u^2))" PositiveSquareParam (fun u p -> 1Q / (-(p ** 2Q) - u ** 2Q)) (fun _ -> allRealDomain)
      entry "1/(a^2 - u^2)" PositiveSquareParam (fun u p -> 1Q / (p ** 2Q - u ** 2Q)) (fun r ->
          [ (-r - 2.0, -r - 0.25); (-r + 0.25, r - 0.25); (r + 0.25, r + 2.0) ])
      entry "1/(u^2 - a^2)" PositiveSquareParam (fun u p -> 1Q / (u ** 2Q - p ** 2Q)) (fun r ->
          [ (-r - 2.0, -r - 0.25); (-r + 0.25, r - 0.25); (r + 0.25, r + 2.0) ])
      entry "1/sqrt(a^2 - u^2)" PositiveSquareParam (fun u p -> 1Q / sqrt (p ** 2Q - u ** 2Q)) (fun r ->
          [ (-r + 0.25, r - 0.25) ])
      entry "1/sqrt(u^2 + a^2)" PositiveSquareParam (fun u p -> 1Q / sqrt (u ** 2Q + p ** 2Q)) (fun _ -> allRealDomain)
      entry "1/sqrt(u^2 - a^2)" PositiveSquareParam (fun u p -> 1Q / sqrt (u ** 2Q - p ** 2Q)) (fun r ->
          [ (-r - 2.0, -r - 0.25); (r + 0.25, r + 2.0) ])
      entry "1/(u*sqrt(u^2 - a^2))" PositiveSquareParam (fun u p -> 1Q / (u * sqrt (u ** 2Q - p ** 2Q))) (fun r ->
          [ (-r - 2.0, -r - 0.25); (r + 0.25, r + 2.0) ])
      // The expanded negation keeps -u a sum when u has an offset; -u alone is -1 times u, and the -1 separates.
      entry "1/(-u*sqrt(u^2 - a^2))" PositiveSquareParam (fun u p -> 1Q / (Algebraic.expand (-u) * sqrt (u ** 2Q - p ** 2Q))) (fun r ->
          [ (-r - 2.0, -r - 0.25); (r + 0.25, r + 2.0) ])
      entry "sqrt(a^2 - u^2)" PositiveSquareParam (fun u p -> sqrt (p ** 2Q - u ** 2Q)) (fun r ->
          [ (-r + 0.25, r - 0.25) ])
      entry "sqrt(u^2 + a^2)" PositiveSquareParam (fun u p -> sqrt (u ** 2Q + p ** 2Q)) (fun _ -> allRealDomain)
      entry "sqrt(u^2 - a^2)" PositiveSquareParam (fun u p -> sqrt (u ** 2Q - p ** 2Q)) (fun r ->
          [ (-r - 2.0, -r - 0.25); (r + 0.25, r + 2.0) ]) ]

type private SlopeChoice =
    | NumericSlope of Expression * float
    | SymbolicPosSlope of float
    | SymbolicNegSlope of float
    | SymbolicRealNonzeroSlope of float

type private ParamChoice =
    | NumericParam of Expression * float
    | SymbolicPosParam of float
    | SymbolicNegParam of float
    | SymbolicRealNonzeroParam of float

type private ExpBaseChoice =
    | NumericBase of Expression * float
    | SymbolicPosNotOneBase of float
    | SymbolicAboveOneBase of float

type private TableTrial =
    { EntryIndex: int
      Slope: SlopeChoice
      Offset: Expression * float
      Scale: Expression
      PosParam: ParamChoice
      ExpBase: ExpBaseChoice
      Frac: float }

type private BackboneTrial =
    { VarName: string
      ParamName: string
      BackboneSum: Expression
      TableBatch: TableTrial list }

let private tableTrialGen = gen {
    let! idx = Gen.choose (0, tableCatalog.Length - 1)
    let! slope =
        Gen.elements
            [ NumericSlope(1Q, 1.0)
              NumericSlope(2Q, 2.0)
              NumericSlope(-3Q, -3.0)
              NumericSlope(1Q / 2Q, 0.5)
              SymbolicPosSlope 2.0
              SymbolicNegSlope -1.5
              SymbolicRealNonzeroSlope -1.5
              SymbolicRealNonzeroSlope 2.0 ]
    let! offset = Gen.elements [ (0Q, 0.0); (1Q, 1.0); (-1Q / 2Q, -0.5) ]
    let! scale = Gen.elements [ 1Q; 2Q; -3Q ]
    let! posParam =
        Gen.elements
            [ NumericParam(2Q, 2.0)
              NumericParam(3Q, 3.0)
              NumericParam(sqrt 2Q, Math.Sqrt 2.0)
              SymbolicPosParam 2.0
              SymbolicNegParam -2.0
              SymbolicRealNonzeroParam 2.0
              SymbolicRealNonzeroParam -2.0 ]
    let! expBase =
        Gen.elements
            [ NumericBase(2Q, 2.0)
              NumericBase(3Q, 3.0)
              NumericBase(1Q / 2Q, 0.5)
              SymbolicPosNotOneBase 2.5
              SymbolicPosNotOneBase 0.5
              SymbolicAboveOneBase 2.5 ]
    let! pct = Gen.choose (10, 90)
    return
        { EntryIndex = idx
          Slope = slope
          Offset = offset
          Scale = scale
          PosParam = posParam
          ExpBase = expBase
          Frac = float pct / 100.0 } }

let private trialsGen = gen {
    let! (v, p) = Gen.elements [ ("x", "t"); ("t", "x") ]
    let choices = backboneAtoms (symbol v) (symbol p)
    let atom = Gen.elements choices
    let term = gen {
        let! k = Gen.elements [ 1Q; 2Q; -3Q; 1Q / 2Q ]
        let! twoAtoms = Gen.elements [ false; true ]
        let! first = atom
        let! second = atom
        return if twoAtoms then k * (first + second) else k * first }
    let! count = Gen.choose (1, 3)
    let! terms = Gen.listOfLength count term
    let! batch = Gen.listOfLength 4 tableTrialGen
    return
        { VarName = v
          ParamName = p
          BackboneSum = List.sum terms
          TableBatch = batch } }

let private samplePoints =
    [ for v in [ -2.5; -0.7; 0.4; 1.3; 2.0 ] do
          for p in [ -1.0; 0.0; 0.5; 2.0 ] -> v, p ]

let private realValue (bindings: (string * float) list) e =
    let symbols = dict [ for name, value in bindings -> name, FloatingPoint.Real value ]
    try
        match Evaluate.evaluate symbols e with
        | FloatingPoint.Real r when Double.IsFinite r -> Some r
        | _ -> None
    with _ -> None

let private complexValue (bindings: (string * System.Numerics.Complex) list) e =
    let symbols = dict [ for name, value in bindings -> name, FloatingPoint.Complex value ]
    try
        match Evaluate.evaluate symbols e with
        | FloatingPoint.Real r when Double.IsFinite r -> Some(System.Numerics.Complex(r, 0.0))
        | FloatingPoint.Complex c when Double.IsFinite c.Real && Double.IsFinite c.Imaginary -> Some c
        | _ -> None
    with _ -> None

let private isIntegralNode = function
    | FunctionN(Integral, _) -> true
    | _ -> false

let private isAbsNode = function
    | Function(Abs, _) -> true
    | _ -> false

/// Every power whose exponent contains p, the parametric powers of Case 5's stated domain.
let rec private parametricPowerBases p e =
    match e with
    | Power(b, n) ->
        (if containsVar p n then [ b ] else []) @ parametricPowerBases p b @ parametricPowerBases p n
    | Sum l | Product l | FunctionN(_, l) -> List.collect (parametricPowerBases p) l
    | Function(_, arg) -> parametricPowerBases p arg
    | _ -> []

/// A point is in the domain when every top-level summand of the integrand is a finite real there
/// and every parametric power has a base that is a positive real (or nonzero when p = -1 under
/// isReal v). A real sum is not enough, because the imaginary parts of two summands can cancel
/// while the primitive of each summand stays complex.
let private inBackboneDomain p f bindings =
    let pVal = bindings |> List.find (fun (name, _) -> symbol name = p) |> snd
    let summands = match f with Sum l -> l | _ -> [ f ]
    summands |> List.forall (realValue bindings >> Option.isSome)
    && parametricPowerBases p f
       |> List.forall (fun b ->
           match realValue bindings b with
           | Some r -> r > 0.0 || (pVal = -1.0 && r <> 0.0)
           | None -> false)

let private checkTableTrial vName (trial: TableTrial) =
    let v = symbol vName
    let sSym = symbol "s"
    let pSym = symbol "p"
    let entry = tableCatalog.[trial.EntryIndex]
    let mExpr, mVal, mAssumptions, mBindings =
        match trial.Slope with
        | NumericSlope(e, f) -> e, f, [], []
        | SymbolicPosSlope f -> sSym, f, [ sSym >. 0Q ], [ "s", f ]
        | SymbolicNegSlope f -> sSym, f, [ sSym <. 0Q ], [ "s", f ]
        | SymbolicRealNonzeroSlope f -> sSym, f, [ Fn.fn "isReal" sSym; sSym <>. 0Q ], [ "s", f ]
    let bExpr, bVal = trial.Offset
    let aExpr, aAbsVal, aAssumptions, aBindings =
        match entry.Param with
        | NoParam -> 1Q, 1.0, [], []
        | PositiveSquareParam ->
            match trial.PosParam with
            | NumericParam(e, f) -> e, Math.Abs f, [], []
            | SymbolicPosParam f -> pSym, Math.Abs f, [ pSym >. 0Q ], [ "p", f ]
            | SymbolicNegParam f -> pSym, Math.Abs f, [ pSym <. 0Q ], [ "p", f ]
            | SymbolicRealNonzeroParam f -> pSym, Math.Abs f, [ Fn.fn "isReal" pSym; pSym <>. 0Q ], [ "p", f ]
        | ExpBaseParam ->
            match trial.ExpBase with
            | NumericBase(e, f) -> e, f, [], []
            | SymbolicPosNotOneBase f -> pSym, f, [ pSym >. 0Q; pSym <>. 1Q ], [ "p", f ]
            | SymbolicAboveOneBase f -> pSym, f, [ pSym >. 1Q ], [ "p", f ]
    let assumptions = (Fn.fn "isReal" v) :: mAssumptions @ aAssumptions
    let u = mExpr * v + bExpr
    let integrand = trial.Scale * entry.Build u aExpr
    let result, complete = integratePartialResWithAssumptions assumptions v integrand
    let shown = $"[{entry.Name}] ∫ {Infix.format integrand} d{vName} = {Infix.format result}"
    Expect.isTrue complete $"table entry must finish: {shown}"
    Expect.isFalse (Structure.exists isIntegralNode result) $"complete table result holds no integral: {shown}"
    let derivative = Differentiation.D v result
    for lo, hi in entry.Components aAbsVal do
        let uVal = lo + trial.Frac * (hi - lo)
        let vVal = (uVal - bVal) / mVal
        let bindings = (vName, vVal) :: mBindings @ aBindings
        let at = $"{shown} at u = {uVal} ({vName} = {vVal}, |a| = {aAbsVal})"
        match realValue bindings integrand with
        | None -> failtestf "stated domain point is not finite real for integrand: %s" at
        | Some expected ->
            Expect.isSome (realValue bindings result) $"primitive is a finite real: {at}"
            match realValue bindings derivative with
            | Some actual ->
                Expect.isLessThanOrEqual
                    (Math.Abs(actual - expected))
                    (1e-9 * Math.Max(1.0, Math.Abs expected))
                    $"derivative {actual} matches integrand {expected}: {at}"
            | None -> failtestf "derivative cannot be evaluated: %s" at

type private Cx = System.Numerics.Complex

/// The integrand families of the default-call property.
type private DefaultFamily =
    | Unary
    | ReciprocalSpelling
    | TrigPair
    | NegatedPair
    | PolynomialPower
    | SymbolicConstant
    | SymbolicExponent
    | LinearPower

type private DefaultTrial =
    { Family: DefaultFamily
      Integrand: Expression
      /// A member of the same family that the default call is known to complete.
      Witness: Expression
      /// Values of the symbolic constant c and the symbolic exponent p.
      Parameters: (string * Cx) list
      /// Points off the real axis.
      Points: Cx list }

let private cSym, pSym = symbol "c", symbol "p"

let private unaryFunctions =
    [ Exp; Ln; Log; Sin; Cos; Tan; Cot; Sec; Csc; Sinh; Cosh; Tanh; Coth; Sech; Csch
      Asin; Acos; Atan; Acot; Asec; Acsc ]

let private hyperbolicFunctions = [ Sinh; Cosh; Tanh; Coth; Sech; Csch ]
let private trigFunctions = [ Sin; Cos; Tan; Cot; Sec; Csc ] @ hyperbolicFunctions

/// Products with an elementary primitive: sec' = sec tan = tan/cos = sin/cos^2, the csc, sech and csch
/// twins, and the logarithmic derivatives sin/cos, cos/sin, sinh/cosh and cosh/sinh.
let private derivativePairs =
    [ (Sec, 1Q), (Tan, 1Q); (Tan, 1Q), (Cos, -1Q); (Sin, 1Q), (Cos, -2Q)
      (Csc, 1Q), (Cot, 1Q); (Cot, 1Q), (Sin, -1Q); (Cos, 1Q), (Sin, -2Q)
      (Sech, 1Q), (Tanh, 1Q); (Tanh, 1Q), (Cosh, -1Q); (Sinh, 1Q), (Cosh, -2Q)
      (Csch, 1Q), (Coth, 1Q); (Coth, 1Q), (Sinh, -1Q); (Cosh, 1Q), (Sinh, -2Q)
      (Sin, 1Q), (Cos, -1Q); (Cos, 1Q), (Sin, -1Q); (Sinh, 1Q), (Cosh, -1Q); (Cosh, 1Q), (Sinh, -1Q) ]

let private linearArgGen = gen {
    let! m = Gen.elements [ 1Q; 2Q; -1Q; -3Q; 1Q / 2Q ]
    let! b = Gen.elements [ 0Q; 1Q; -1Q / 2Q ]
    return m * x + b }

// Each family generator takes witness: with it, the generator draws only members that the default call
// completes. The default call holds asec and acsc, which need real-domain assumptions.
let private unaryGen witness = gen {
    let! fn = Gen.elements (if witness then List.except [ Asec; Acsc ] unaryFunctions else unaryFunctions)
    let! u = linearArgGen
    return Function(fn, u) }

/// The default call holds the hyperbolic squares, such as sinh^2 and tanh^-2.
let private reciprocalGen witness = gen {
    let! fn = Gen.elements trigFunctions
    let! k = Gen.elements (if witness && List.contains fn hyperbolicFunctions then [ -1Q ] else [ -1Q; -2Q; 2Q ])
    let! u = linearArgGen
    return Function(fn, u) ** k }

/// Two trig or hyperbolic factors; with negated, one factor takes the negated argument,
/// spelled -1 times u or expanded. The default call holds -1 times a sum (task-06afc7a5).
let private pairGen negated witness = gen {
    let factor = Gen.zip (Gen.elements trigFunctions) (Gen.elements [ 1Q; -1Q; -2Q ])
    let! (fn1, k1), (fn2, k2) =
        if witness then Gen.elements derivativePairs
        else Gen.frequency [ 4, Gen.elements derivativePairs; 1, Gen.zip factor factor ]
    let! u = linearArgGen
    let! negateFirst = Gen.elements [ false; true ]
    let! minusU = Gen.elements (if witness then [ Algebraic.expand (-u) ] else [ -u; Algebraic.expand (-u) ])
    let u1, u2 = if not negated then u, u elif negateFirst then minusU, u else u, minusU
    return Function(fn1, u1) ** k1 * Function(fn2, u2) ** k2 }

/// The table covers powers of x^2 + a^2, a^2 - x^2 and x^2 - a^2; the default call holds some powers
/// of the other bases.
let private polynomialPowerGen witness = gen {
    let tableBases = [ x ** 2Q + 1Q; 4Q - x ** 2Q; x ** 2Q - 4Q ]
    let otherBases =
        [ 2Q * (x + 1Q) ** 2Q + 3Q; -((x - 1Q) ** 2Q) - 2Q; x ** 2Q + x + 1Q; x ** 3Q + 1Q; 2Q * x ** 2Q - 3Q * x ]
    let! b = Gen.elements (if witness then tableBases else tableBases @ otherBases)
    let! n = Gen.elements [ -1Q; -1Q / 2Q; 1Q / 2Q; 2Q; 3Q ]
    return b ** n }

let private linearPowerGen = gen {
    let! u = linearArgGen
    let! n = Gen.elements [ -2Q; -3Q / 2Q; -1Q; -1Q / 2Q; 0Q; 1Q / 2Q; 1Q; 3Q / 2Q; 2Q; 5Q / 2Q; 3Q ]
    let! expBase = Gen.elements [ 2Q; 3Q; 1Q / 2Q ]
    let! exponential = Gen.frequency [ 4, Gen.constant false; 1, Gen.constant true ]
    return if exponential then expBase ** u else u ** n }

let private symbolicConstantGen witness = gen {
    let! k = Gen.elements [ cSym; cSym ** 2Q; sqrt cSym; 2Q * cSym; 1Q / cSym ]
    let! inner = Gen.oneof [ unaryGen witness; reciprocalGen witness; linearPowerGen; pairGen false witness ]
    return k * inner }

let private familyGen witness family =
    match family with
    | Unary -> unaryGen witness
    | ReciprocalSpelling -> reciprocalGen witness
    | TrigPair -> pairGen false witness
    | NegatedPair -> pairGen true witness
    | PolynomialPower -> polynomialPowerGen witness
    | SymbolicConstant -> symbolicConstantGen witness
    // The bound p of the trial selects the ln branch at p = -1 or the power branch otherwise.
    | SymbolicExponent -> Gen.map (fun u -> u ** pSym) linearArgGen
    | LinearPower -> linearPowerGen

let private defaultTrialGen = gen {
    let! family =
        Gen.frequency
            [ 3, Gen.constant Unary; 3, Gen.constant ReciprocalSpelling; 3, Gen.constant TrigPair
              4, Gen.constant NegatedPair; 3, Gen.constant PolynomialPower; 2, Gen.constant SymbolicConstant
              2, Gen.constant SymbolicExponent; 2, Gen.constant LinearPower ]
    let! integrand = familyGen false family
    let! witness = familyGen true family
    let! c = Gen.elements [ Cx(1.5, 0.0); Cx(0.8, -0.6) ]
    let! p = Gen.elements [ -1.0; -2.0; -0.5; 0.5; 2.5; 3.0 ]
    // The offsets keep a point off the lines where a linear argument has a rational real part.
    let point = gen {
        let! re = Gen.choose (-500, 499)
        let! im = Gen.choose (0, 1000)
        let! upper = Gen.elements [ 1.0; -1.0 ]
        return Cx((float re + 0.37) / 250.0, upper * (0.30013 + 1.2 * float im / 1000.0)) }
    let! points = Gen.listOfLength 3 point
    return
        { Family = family
          Integrand = integrand
          Witness = witness
          Parameters = [ "c", c; "p", Cx(p, 0.0) ]
          Points = points } }

/// Checks a complete primitive at one point. Returns None when the integrand is not finite and
/// moderate there, otherwise the number of difference directions skipped because the stencil is
/// not smooth (it crosses a branch cut or runs too close to a pole).
let private checkDefaultPoint shown (at: Cx -> Expression -> Cx option) primitive derivative f (z: Cx) =
    match at z f with
    | Some fz when fz.Magnitude <= 1e4 ->
        let scale = Math.Max(1.0, fz.Magnitude)
        let where = $"{shown} at x = {z}, integrand {fz}"
        match at z derivative with
        | Some d ->
            Expect.isLessThanOrEqual (d - fz).Magnitude (1e-8 * scale) $"D of the primitive {d} matches: {where}"
        | None -> failtestf "D of the primitive cannot be evaluated: %s" where
        let h = 1e-5
        let skipped =
            [ Cx.One; Cx.ImaginaryOne ]
            |> List.filter (fun dir ->
                let quotient step =
                    match at (z + step * dir) primitive, at (z - step * dir) primitive with
                    | Some up, Some down -> (up - down) / (2.0 * step * dir)
                    | _ -> failtestf "the primitive is not finite beside %s, direction %O" where dir
                let dh, d2h = quotient h, quotient (2.0 * h)
                let curvature = (dh - d2h).Magnitude
                if curvature > 1e-4 * scale then true
                else
                    Expect.isLessThanOrEqual (dh - fz).Magnitude (1e-6 * scale + 3.0 * curvature)
                        $"central difference {dh} along {dir} matches: {where}"
                    false)
        Some skipped.Length
    | _ -> None

[<Tests>]
let tests =
    testList "Integration" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 300 }
            "backbone and lookup table primitives differentiate to the integrand across every stated domain component"
            (Prop.forAll (Arb.fromGen trialsGen) (fun trial ->
                for tableTrial in trial.TableBatch do
                    checkTableTrial trial.VarName tableTrial
                let v, p = symbol trial.VarName, symbol trial.ParamName
                let f = trial.BackboneSum
                let result, complete = integratePartialResWithAssumptions [ Fn.fn "isReal" v ] v f
                let shown = $"∫ {Infix.format f} d{trial.VarName} = {Infix.format result}"
                if complete then
                    Expect.isFalse (Structure.exists isIntegralNode result) $"a complete result holds no integral: {shown}"
                let finitePart = Structure.recursiveMap (fun e -> if isIntegralNode e then 0Q else e) result
                let derivative = Differentiation.D v result
                for vValue, pValue in samplePoints do
                    let bindings = [ trial.VarName, vValue; trial.ParamName, pValue ]
                    if inBackboneDomain p f bindings then
                        let at = $"{shown} at {trial.VarName} = {vValue}, {trial.ParamName} = {pValue}"
                        let integrand = (realValue bindings f).Value
                        Expect.isSome (realValue bindings finitePart) $"the result is a finite real: {at}"
                        match realValue bindings derivative with
                        | Some d ->
                            Expect.isLessThanOrEqual (Math.Abs(d - integrand)) (1e-9 * Math.Max(1.0, Math.Abs integrand))
                                $"the derivative {d} matches the integrand {integrand}: {at}"
                        | None -> failtestf "the derivative cannot be evaluated: %s" at))

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 1000 }
            "every complete primitive of the default call differentiates to the integrand off the real axis"
            (Prop.forAll (Arb.fromGen defaultTrialGen) (fun trial ->
                let at z e = complexValue (("x", z) :: trial.Parameters) e
                // The skipped-direction counts at the usable points of a complete result, or None when held.
                let check f =
                    let result, complete = integratePartialRes x f
                    let shown = $"[{trial.Family}] ∫ {Infix.format f} dx = {Infix.format result}"
                    if not complete then shown, None
                    else
                        Expect.isFalse (Structure.exists isIntegralNode result) $"a complete result holds no integral: {shown}"
                        let derivative = Differentiation.D x result
                        shown, Some(List.choose (checkDefaultPoint shown at result derivative f) trial.Points)
                match check trial.Witness with
                | shown, None -> failtestf "the default call holds a known-completing witness: %s" shown
                | shown, Some skipped ->
                    Expect.contains skipped 0 $"both differences run at some point of {trial.Points}: {shown}"
                let outcome, skips =
                    match check trial.Integrand with
                    | _, None -> "held", 0
                    | _, Some [] -> "complete, no usable point", 0
                    | _, Some skipped -> "complete", List.sum skipped
                true
                |> Prop.classify (skips > 0) "a difference direction skipped"
                |> Prop.collect $"{trial.Family}: {outcome}"))

        testCase "complex-safe default and complex arguments along a real variable avoid abs" <| fun _ ->
            let z = System.Numerics.Complex(1.0, 1.0)
            for integrand, expected in [ 1Q / x, ln x; tan x, -ln (cos x) ] do
                let result, complete = integratePartialRes x integrand
                Expect.isTrue complete $"complex-safe default finishes {Infix.format integrand}"
                Expect.equal result expected $"complex-safe default omits abs for {Infix.format integrand}"
                Expect.isFalse (Structure.exists isAbsNode result) $"no abs in {Infix.format result}"
                let dVal = complexValue [ "x", z ] (Differentiation.D x result)
                let fVal = complexValue [ "x", z ] integrand
                match dVal, fVal with
                | Some dv, Some fv ->
                    Expect.isLessThanOrEqual (dv - fv).Magnitude (1e-9 * Math.Max(1.0, fv.Magnitude))
                        $"complex derivative matches at x = 1 + i for {Infix.format integrand}"
                | _ -> failtestf "complex evaluation failed for %s" (Infix.format integrand)

            let iExpr = Constant Constant.I
            for integrand in [ tan (iExpr * x); 1Q / (iExpr * x + 1Q) ] do
                let result, complete = integratePartialResWithAssumptions [ Fn.fn "isReal" x ] x integrand
                Expect.isTrue complete $"complex argument along real x finishes {Infix.format integrand}"
                Expect.isFalse (Structure.exists isAbsNode result) $"complex argument omits abs in {Infix.format result}"
                let dVal = complexValue [ "x", System.Numerics.Complex(1.3, 0.0) ] (Differentiation.D x result)
                let fVal = complexValue [ "x", System.Numerics.Complex(1.3, 0.0) ] integrand
                match dVal, fVal with
                | Some dv, Some fv ->
                    Expect.isLessThanOrEqual (dv - fv).Magnitude (1e-9 * Math.Max(1.0, fv.Magnitude))
                        $"derivative matches along real x for {Infix.format integrand}"
                | _ -> failtestf "complex evaluation failed for %s" (Infix.format integrand)

        testCase "table entries stay held when required assumptions are absent" <| fun _ ->
            let heldCases =
                [ [], 1Q / (a ** 2Q + x ** 2Q)
                  [], 1Q / (a ** 2Q - x ** 2Q)
                  [], 1Q / sqrt (a ** 2Q - x ** 2Q)
                  [], 1Q / sqrt (x ** 2Q + a ** 2Q)
                  [], 1Q / sqrt (x ** 2Q - a ** 2Q)
                  [], sqrt (a ** 2Q - x ** 2Q)
                  [], 1Q / (x * sqrt (x ** 2Q - 4Q))
                  [], Function(Asec, x)
                  [], Function(Acsc, x)
                  [], a ** x
                  [ a >. 0Q ], a ** x
                  [], sin (mSym * x)
                  [], 1Q / (mSym * x + 1Q)
                  [], sqrt (mSym * x)
                  [ Fn.fn "isReal" a ], 1Q / ((x + 1Q) ** 2Q + a ** 2Q)
                  [ a <>. 0Q ], 1Q / ((x + 1Q) ** 2Q + a ** 2Q)
                  [ Fn.fn "isReal" x ], 1Q / (x ** 2Q + x) ]
            for assumptions, integrand in heldCases do
                let result, complete = integratePartialResWithAssumptions assumptions x integrand
                Expect.isFalse complete $"expected held for {Infix.format integrand} under {assumptions}"
                Expect.equal result (integral x integrand) $"held shape preserved for {Infix.format integrand}"

        testCase "direct versus piecewise power form, sqrt(2) remainder, and positive x logarithm" <| fun _ ->
            for assumptions in [ [ a >. 0Q ]; [ a <>. -1Q ] ] do
                let result, complete = integratePartialResWithAssumptions assumptions x (x ** a)
                Expect.isTrue complete "x^a finishes with a <> -1 evidence"
                Expect.equal result (x ** (a + 1Q) / (a + 1Q)) "direct power formula without piecewise"

            let piecewiseResult, piecewiseComplete = integratePartialRes x (x ** a)
            Expect.isTrue piecewiseComplete "x^a finishes without assumptions"
            match piecewiseResult with
            | FunctionN(Piecewise, _) -> ()
            | other -> failtestf "expected piecewise for unconstrained x^a, got %A" other

            let sqrt2Result, sqrt2Complete = integratePartialRes x (1Q / ((x + 1Q) ** 2Q + sqrt 2Q))
            Expect.isTrue sqrt2Complete $"1/((x+1)^2 + sqrt(2)) finishes: {Infix.format sqrt2Result}"

            let posLogResult, posLogComplete = integratePartialResWithAssumptions [ x >. 0Q ] x (1Q / x)
            Expect.isTrue posLogComplete "1/x under x > 0 finishes"
            Expect.equal posLogResult (ln x) "1/x under x > 0 omits abs"

        testCase "the rules this fix keeps give a complete result" <| fun _ ->
            for v, f in [ x, Function(Log, x)
                          t, 1Q / ((t + 1Q) ** 2Q + 1Q)
                          x, 1Q / ((x + 1Q) ** 2Q + 4Q)
                          x, 1Q / ((x + 1Q) ** 2Q + Constant Constant.Pi)
                          x, x ** a
                          x, (2Q * x + 1Q) ** a
                          x, x ** Approximation (Approximation.Real 2.5)
                          x, 3Q * (x + sin x) ] do
                let result, complete = integratePartialRes v f
                Expect.isTrue complete $"∫ {Infix.format f} d{Infix.format v} = {Infix.format result} is complete"

        testCase "inconsistent assumptions are rejected" <| fun _ ->
            for bad in [ [ a >. 0Q; a <=. 0Q ]
                         [ a <>. a ]
                         [ a >=. 2Q; a <=. 2Q; a <>. 2Q ] ] do
                Expect.throwsT<ArgumentException>
                    (fun () -> integratePartialResWithAssumptions bad x (1Q / (a ** 2Q + x ** 2Q)) |> ignore)
                    $"inconsistent assumptions throw: {bad}"

        testCase "a scaled sum with a held summand keeps one integral sign and its coefficient" <| fun _ ->
            Expect.equal (integratePartialRes x (x + 2Q * (x + abs x)))
                (3Q * x ** 2Q / 2Q + 2Q * integral x (abs x), false)
                "∫ x + 2(x + |x|) dx"
    ]