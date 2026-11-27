module SimpleSymbolics.Tests.StructureTests

open Expecto
open MathNet.Symbolics
open MathNet.Symbolics.Core

[<Tests>]
let recursiveMapTests =
    testCase "recursiveMap visits Piecewise branches and interval endpoints" <| fun _ ->
        let input =
            FunctionN (Piecewise,
                [ Tupled [ Interval (V "lower", V "upper")
                           FunctionN (GreaterThan, [ V "left"; V "right" ]) ]
                  V "fallback" ])

        let expected =
            FunctionN (Piecewise,
                [ Tupled [ Interval (V "mapped_lower", V "mapped_upper")
                           FunctionN (GreaterThan, [ V "mapped_left"; V "mapped_right" ]) ]
                  V "mapped_fallback" ])

        let rename = function
            | Identifier (Symbol name) -> V ("mapped_" + name)
            | e -> e

        Expect.equal (Core.Structure.recursiveMap rename input) expected
            "Both interval endpoints, both comparison operands and the default are renamed"
