// Smoke tests for the piecewise DSL in Utils.fs
// (cases / when_ / otherwise, the dotted predicates, and the IsPiecewise pattern).
// Run from the Simple-Symbolics project directory:
// dotnet fsi Lab/piecewise-smoke.fsx

#r "nuget: MathNet.Numerics.FSharp, 5.0.0"
#r "nuget: MathNet.Symbolic.Ext, 0.49.75"
#r "nuget: PeterO.Numbers, 1.8.2"
#r "nuget: Prelude, 2.0.14"
#r "../bin/Debug/net8/Simple-Symbolics.dll"

open MathNet.Symbolics
open MathNet.Symbolics.Utils

let check label expected actual =
    if actual <> expected then
        failwithf "%s: expected %A, got %A" label expected actual

let x = symbol "x"

// ReLU built through the DSL: 0 when x <= 0, otherwise x.
let relu =
    cases [ when_ (x <=. 0Q) 0Q
            otherwise x ]

let evaluateAt value =
    Evaluate.evaluate (dict [ "x", FloatingPoint.Real value ]) relu

check "relu(-2)" (FloatingPoint.Real 0.0) (evaluateAt -2.0)
check "relu(0)" (FloatingPoint.Real 0.0) (evaluateAt 0.0)
check "relu(3)" (FloatingPoint.Real 3.0) (evaluateAt 3.0)

// The DSL must produce the canonical representation upstream renders/differentiates.
check
    "relu structure"
    (FunctionN(Piecewise, [ Tupled [ Expression.Zero; x <=. 0Q ]; x ]))
    relu

// IsPiecewise round-trips the branches (value, condition) and the default.
match relu with
| IsPiecewise(branches, defaultValue) ->
    check "relu branches" [ Expression.Zero, (x <=. 0Q) ] branches
    check "relu default" x defaultValue
| other -> failwithf "relu did not match IsPiecewise: %A" other

// Derivative is itself piecewise and evaluates to the ReLU subgradient.
let reluDerivative = Calculus.differentiate2 x relu
let evaluateDerivativeAt value =
    Evaluate.evaluate (dict [ "x", FloatingPoint.Real value ]) reluDerivative

check "relu'(-2)" (FloatingPoint.Real 0.0) (evaluateDerivativeAt -2.0)
check "relu'(0)" (FloatingPoint.Real 0.0) (evaluateDerivativeAt 0.0)
check "relu'(3)" (FloatingPoint.Real 1.0) (evaluateDerivativeAt 3.0)

// Rendering matches the upstream cases formatting.
check
    "relu infix"
    "piecewise { 0 if x <= 0; x otherwise }"
    (Infix.format relu)

check
    "relu latex"
    "\\begin{cases}\n0 & \\text{if } x \\le 0 \\\\\nx & \\text{otherwise}\n\\end{cases}"
    (LaTeX.format relu)

// Constant guards fold: a true leading guard collapses to its value...
check "true guard folds" 9Q (cases [ when_ (1Q <=. 2Q) 9Q; otherwise 4Q ])
// ...and a false guard drops, leaving the default.
check "false guard drops" 4Q (cases [ when_ (1Q >. 2Q) 9Q; otherwise 4Q ])

// Logical combinators compose into the expected predicate.
let compound = any [ x <. 0Q; notc (x ==. 0Q) ]
check "compound infix" "(x < 0) or (not (x = 0))" (Infix.format compound)

// otherwise must be the final case.
let misplacedOtherwise () =
    cases [ otherwise x; when_ (x <=. 0Q) 0Q ] |> ignore

match (try misplacedOtherwise (); None with ex -> Some ex) with
| Some _ -> ()
| None -> failwith "expected misplaced otherwise to raise"

printfn "Piecewise DSL smoke tests passed."
