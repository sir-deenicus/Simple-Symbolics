module SimpleSymbolics.Tests.IntegrationTests

open System
open Expecto
open FsCheck.FSharp
open MathNet.Symbolics
open MathNet.Symbolics.Core
open MathNet.Symbolics.Operators
open MathNet.Symbolics.Utils
open MathNet.Symbolics.Integration

let private x, t, a = symbol "x", symbol "t", symbol "a"

/// The atoms of the backbone property for integration variable v and parameter p.
let private atoms (v: Expression) (p: Expression) =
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

/// The integration variable is x or t, the parameter is the other symbol, and the integrand
/// is a sum of one to three terms k*atom or k*(atom + atom).
let private integrands = gen {
    let! (v, p) = Gen.elements [ ("x", "t"); ("t", "x") ]
    let choices = atoms (symbol v) (symbol p)
    let atom = Gen.elements choices
    let term = gen {
        let! k = Gen.elements [ 1Q; 2Q; -3Q; 1Q / 2Q ]
        let! twoAtoms = Gen.elements [ false; true ]
        let! first = atom
        let! second = atom
        return if twoAtoms then k * (first + second) else k * first }
    let! count = Gen.choose (1, 3)
    let! terms = Gen.listOfLength count term
    return v, p, List.sum terms }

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

let private isIntegralNode = function
    | FunctionN(Integral, _) -> true
    | _ -> false

/// Every power whose exponent contains p, the parametric powers of Case 5's stated domain.
let rec private parametricPowerBases p e =
    match e with
    | Power(b, n) ->
        (if containsVar p n then [ b ] else []) @ parametricPowerBases p b @ parametricPowerBases p n
    | Sum l | Product l | FunctionN(_, l) -> List.collect (parametricPowerBases p) l
    | Function(_, arg) -> parametricPowerBases p arg
    | _ -> []

/// A point is in the domain when the integrand is a finite real there and every parametric
/// power has a base that is a positive real, which keeps it off the principal logarithm's cut.
let private inDomain p f bindings =
    realValue bindings f |> Option.isSome
    && parametricPowerBases p f
       |> List.forall (fun b -> match realValue bindings b with Some r -> r > 0.0 | None -> false)

[<Tests>]
let tests =
    testList "Integration" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "a backbone result differentiates to the integrand and a complete one holds no integral"
            (Prop.forAll (Arb.fromGen integrands) (fun (vName, pName, f) ->
                let v, p = symbol vName, symbol pName
                let result, complete = integratePartialRes v f
                let shown = $"∫ {Infix.format f} d{vName} = {Infix.format result}"
                if complete then
                    Expect.isFalse (Structure.exists isIntegralNode result) $"a complete result holds no integral: {shown}"
                let finitePart = Structure.recursiveMap (fun e -> if isIntegralNode e then 0Q else e) result
                let derivative = Differentiation.D v result
                for vValue, pValue in samplePoints do
                    let bindings = [ vName, vValue; pName, pValue ]
                    if inDomain p f bindings then
                        let at = $"{shown} at {vName} = {vValue}, {pName} = {pValue}"
                        let integrand = (realValue bindings f).Value
                        Expect.isSome (realValue bindings finitePart) $"the result is a finite real: {at}"
                        match realValue bindings derivative with
                        | Some d ->
                            Expect.isLessThanOrEqual (Math.Abs(d - integrand)) (1e-9 * Math.Max(1.0, Math.Abs integrand))
                                $"the derivative {d} matches the integrand {integrand}: {at}"
                        | None -> failtestf "the derivative cannot be evaluated: %s" at))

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

        testCase "a scaled sum with a held summand keeps one integral sign and its coefficient" <| fun _ ->
            Expect.equal (integratePartialRes x (x + 2Q * (x + abs x)))
                (3Q * x ** 2Q / 2Q + 2Q * integral x (abs x), false)
                "∫ x + 2(x + |x|) dx"
    ]
