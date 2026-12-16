module SimpleSymbolics.Tests.CalculatorBehaviourTests

open System.Numerics
open Expecto
open FsCheck.FSharp
open FSharp.Data.Adaptive
open MathNet.Numerics
open MathNet.Symbolics
open MathNet.Symbolics.NumberProperties
open SimpleSymbolics.MathLang.Types
open SimpleSymbolics.MathLang.Parser
open SimpleSymbolics.MathLang.Eval

let private run env text = (parseIn env text |> eval env).PrettyPrint()
let private runOrFail env text = try run env text with ex -> ex.Message

// A variable chain: ta <- c, then each later variable reads an earlier one, directly or through a function.
let private variables = [ "ta"; "tb"; "tc"; "td"; "te"; "tf" ]
let private functions = [ "fa"; "fb"; "fc"; "fd"; "fe"; "ff" ]

let private link parentLimit = gen {
    let! parent = Gen.choose (0, parentLimit)
    let! viaFunction = Gen.elements [false; true]
    return parent, viaFunction }

let private cycleCases = gen {
    let! length = Gen.choose (2, 6)
    let! start = Gen.choose (0, 9)
    let! links = [ 1 .. length - 1 ] |> List.map (fun i -> link (i - 1)) |> Gen.sequenceToList
    let! target = Gen.choose (0, length - 1)
    let! source = Gen.choose (0, length - 1)
    return start, List.ofSeq links, target, source }

let private cycleModel (start, links: (int * bool) list, target, source) =
    // The parent of variable i + 1 is fst links[i]; the chain of a variable runs to variable 0.
    let parent i = fst links[i - 1]
    let rec chain i = if i = 0 then [0] else i :: chain (parent i)
    let rec depth i = if i = 0 then 0 else 1 + depth (parent i)
    let value i = start + depth i
    let path = chain source |> List.takeWhile ((<>) target)
    let circular = List.contains target (chain source)
    circular, value, (if circular then target :: (path @ [target]) else [])

let private integerLists = gen {
    let! length = Gen.choose (2, 5)
    return! Gen.listOfLength length (Gen.choose (1, 300)) }

let private roundCases = gen {
    let! numerator = Gen.choose (-5000, 5000)
    let! denominator = Gen.elements [1; 2; 3; 7; 8; 20; 200]
    let! places = Gen.choose (0, 3)
    return numerator, denominator, places }

// Each generated operand comes as plain text and as the same text with spaces around its operators
// and inside the brackets of a grouped unit.
let private spacedUnitCases = gen {
    let spaces = Gen.elements [""; " "; "  "]
    let unitPower = gen {
        let! unit = Gen.elements ["m"; "kg"; "s"; "ft"; "hr"; "L"]
        let! power = Gen.elements [""; "^2"; "^3"]
        return unit + power }
    let flat = gen {
        let! op = Gen.elements ["*"; "/"]
        let! before = spaces
        let! after = spaces
        let! unit = unitPower
        return op + unit, before + op + after + unit }
    let grouped = gen {
        let! op = Gen.elements ["*"; "/"]
        let! before = spaces
        let! after = spaces
        let! first = unitPower
        let! innerPlain, innerSpaced = flat
        let! opening = spaces
        let! closing = spaces
        return $"{op}({first}{innerPlain})", $"{before}{op}{after}({opening}{first}{innerSpaced}{closing})" }
    let operand = Gen.oneof [flat; grouped]
    let! amount = Gen.choose (1, 99)
    let! first = unitPower
    let! count = Gen.choose (1, 3)
    let! rest = Gen.listOfLength count operand
    let! target = Gen.listOfLength 2 operand
    let! withTarget = Gen.elements [false; true]
    let write pick operands = operands |> List.map pick |> String.concat ""
    let text pick =
        let conversion = if withTarget then $" : kg{write pick target}" else ""
        $"{amount} {first}{write pick rest}{conversion}"
    return text snd, text fst }

let private lengthScales = [ "m", 1N; "cm", 1N / 100N; "km", 1000N ]

let private powerCases = gen {
    let! amount = Gen.choose (-50, 50)
    let! source = Gen.elements lengthScales
    let! target = Gen.elements lengthScales
    let! power = Gen.elements [2; 3]
    return amount, source, target, power }

[<Tests>]
let tests =
    testList "Calculator behaviour" [
        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "an assignment is refused exactly when it closes a cycle and then leaves the binding alone"
            (Prop.forAll (Arb.fromGen cycleCases) (fun ((start, links, target, source) as case) ->
                let env = Env.Create()
                run env $"ta <- {start}" |> ignore
                links |> List.iteri (fun i (parent, viaFunction) ->
                    let child = i + 1
                    if viaFunction then
                        run env $"{functions[child]}(x) = x + {variables[parent]}" |> ignore
                        run env $"{variables[child]} <- {functions[child]}(1)" |> ignore
                    else run env $"{variables[child]} <- {variables[parent]} + 1" |> ignore)
                let circular, value, path = cycleModel case
                let before = run env variables[target]
                let result = run env $"{variables[target]} <- {variables[source]} + 5"
                if circular then
                    let expectedPath = path |> List.map (fun i -> variables[i]) |> String.concat " -> "
                    Expect.equal result $"{variables[target]} would be circular: {expectedPath}" "a cycle is refused"
                    Expect.equal (run env variables[target]) before "a refused assignment keeps the old value"
                else
                    Expect.equal result (string (value source + 5)) "the assignment is accepted"
                    Expect.equal (run env variables[target]) result "the new binding is read back"))

        testCase "a result fetched earlier follows a rebinding, a redefinition and a newly bound name" <| fun _ ->
            let env = Env.Create()
            run env "ta <- 3" |> ignore
            run env "tb <- ta * 2 + 1" |> ignore
            run env "tv <- tz + 1" |> ignore
            run env "tf(x) = x + ta" |> ignore
            run env "tc <- tf(1)" |> ignore
            let live text = evalLive env (parseIn env text)
            let show (value: aval<ExpressionChoice>) = (AVal.force value).PrettyPrint()
            let afterTb, throughFunction, free = live "tb + 1", live "tc", live "tv"
            Expect.equal (show afterTb) "8" "before"
            run env "ta <- 10" |> ignore
            Expect.equal (show afterTb) "22" "after the binding changes"
            Expect.equal (show throughFunction) "11" "through a function"
            run env "tf(x) = x * ta" |> ignore
            Expect.equal (show throughFunction) "10" "after the function is redefined"
            Expect.equal (show free) "tz + 1" "a free name stays symbolic"
            run env "tz <- 5" |> ignore
            Expect.equal (show free) "6" "after the free name is bound"

        testCase "user functions: arity errors, nested calls, shadowing, unknown names and case" <| fun _ ->
            let env = Env.Create()
            Expect.equal (run env "tadd(x, y) = x + y") "defined tadd/2" "definition"
            Expect.equal (runOrFail env "tadd(1, 2, 3)") "Arity mismatch: tadd expects 2 args, got 3" "too many arguments"
            Expect.equal (runOrFail env "cos(1, 2)") "cos expects 1 argument, got 2" "built-in arity"
            Expect.equal (runOrFail env "round(1, 2, 3)") "round expects 1 to 2 arguments, got 3" "round arity"
            Expect.equal (run env "tadd(2+3, 4)") "9" "expression arguments"
            Expect.equal (run env "tadd(cos(0), 4)") "5" "a call as an argument"
            run env "tsq(x) = x^2" |> ignore
            Expect.equal (run env "tsq(tsq(2))") "16" "nested calls"
            Expect.equal (run env "2^tsq(2)") "16" "a call in an exponent"
            Expect.equal (run env "TSQ(3)") "9" "function names ignore case"
            Expect.equal (run env "nosuch(2) + 1") "nosuch is not a function, so it cannot be applied" "unknown function"
            Expect.equal (run env "solve for x in tadd(x, 1) = 3") "x = 2" "solve through a user function"
            run env "ta <- 3" |> ignore
            Expect.equal (run env "tsh(ta) = ta + 1") "defined tsh/1" "a parameter named like a binding"
            Expect.equal (run env "tsh(10)") "11" "the parameter shadows the binding"

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "gcd and lcm of a list fold over every argument"
            (Prop.forAll (Arb.fromGen integerLists) (fun numbers ->
                let big = numbers |> List.map BigInteger
                let lcm a b = a * b / BigInteger.GreatestCommonDivisor(a, b)
                let arguments = numbers |> List.map string |> String.concat ", "
                let env = Env.Create()
                Expect.equal (run env $"gcd({arguments})") (string (List.reduce (fun a b -> BigInteger.GreatestCommonDivisor(a, b)) big)) "gcd"
                Expect.equal (run env $"lcm({arguments})") (string (List.reduce lcm big)) "lcm"))

        testCase "built-in argument errors and case" <| fun _ ->
            let env = Env.Create()
            Expect.equal (runOrFail env "round(2.345, x)") "round: the precision must be an integer, as in round(x, 3)" "symbolic precision"
            Expect.equal (runOrFail env "gcd(1/2, 3)") "Undefined" "gcd of a non-integer"
            Expect.equal (run env "GCD(8, 12)") "4" "built-in names ignore case"

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "round to n places is half away from zero on the exact value"
            (Prop.forAll (Arb.fromGen roundCases) (fun (numerator, denominator, places) ->
                let expected = QuantityFunctionTests.rounded (BigRational.FromInt numerator / BigRational.FromInt denominator) places
                let env = Env.Create()
                // Whole numbers stay exact; places above 0 come back as a float of the exact grid value.
                match parseIn env $"round({numerator}/{denominator}, {places})" |> eval env with
                | PureExpression value when places = 0 -> value = Expression.FromRational expected
                | PureExpression value ->
                    match Expression.toFloat value with
                    | Some actual -> abs (actual - float expected) <= 1e-10 * max 1.0 (abs (float expected))
                    | None -> false
                | _ -> false))

        testCase "float prints six significant digits and round prints its places, in scientific form outside the plain range" <| fun _ ->
            let env = Env.Create()
            for input, expected in
                [ "1/3 : float", "0.333333"; "sqrt(2) : float", "1.41421"; "0.1 + 0.2 : float", "0.3"; "0 : float", "0"
                  "1/12345 : float", "8.10045*10^(-5)"; "2^100 : float", "1.26765*10^30"
                  "-1/12345 : float", "-8.10045*10^(-5)"; "x/3 : float", "0.333333*x"; "round(x^3/3, 2)", "0.33*x³"
                  "round(12345/7, 2)", "1763.57"; "round(2.345, 2)", "2.35"; "round(-5/2)", "-3"; "round(0.04)", "0" ] do
                Expect.equal (run env input) expected input

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "spaces around the operators of a unit expression do not change how it parses"
            (Prop.forAll (Arb.fromGen spacedUnitCases) (fun (spaced, unspaced) ->
                let env = Env.Create()
                Expect.equal (parseIn env spaced) (parseIn env unspaced) $"'{spaced}' against '{unspaced}'"))

        testCase "an operator that is not followed by a unit is arithmetic" <| fun _ ->
            let env = Env.Create()
            for input, expected in [ "(1 + 2) m / 2", "1.5 m"; "6 m / 2", "3 m"; "1 m / 2", "0.5 m"; "1 kg + 1 kg", "2 kg" ] do
                Expect.equal (run env input) (run env expected) input
            match parseIn env "5 m^3 * 3 kg * 2" with
            | Multiply(Multiply(UnitExpr(_, UnitExpr.Power(UnitExpr.BasicUnit UnitTypes.M, 3)), UnitExpr(_, _)), Number _) -> ()
            | other -> failtestf "The unit absorbed the arithmetic: %A" other

        testPropertyWithConfig { FsCheckConfig.defaultConfig with maxTest = 200 }
            "a unit power converts by the scale ratio to that power"
            (Prop.forAll (Arb.fromGen powerCases) (fun (amount, (source, sourceScale), (target, targetScale), power) ->
                let expected = BigRational.FromInt amount * BigRational.Pow(sourceScale / targetScale, power)
                let env = Env.Create()
                match parseIn env $"{amount} {source}^{power} : {target}^{power}" |> eval env with
                | ForcedUnitExpression(value, _, _) -> value = Expression.FromRational expected
                | _ -> false))

        testCase "powers belong to the whole unit, including plural names and brackets" <| fun _ ->
            let env = Env.Create()
            Expect.equal (run env "(1000 m)^3 : L") "1000000000000 L (Volume)" "a bracketed quantity takes the power"
            Expect.equal (run env "2 meters^3 : L") (run env "2 m^3 : L") "a plural name keeps its power"
            match parseIn env "1000 (m*s)^2" with
            | UnitExpr(Number c, UnitExpr.Power(UnitExpr.Multiply(_, _), 2)) -> Expect.equal c (Expression.FromInt32 1000) "coefficient"
            | other -> failtestf "The power left the unit: %A" other

        testCase "D takes the variable first and means d/dx" <| fun _ ->
            let env = Env.Create()
            Expect.equal (parseIn env "D(x, x+y)") (parseIn env "d/dx (x+y)") "D matches Leibniz order"
            Expect.equal (parseIn env "D(y, x)") (parseIn env "d/dy x") "D with a second variable"
            Expect.equal (run env "D(y, D(x, x*y^2))?") "2*y" "nested derivatives evaluate"

        testCase "added scalar builtins match independent numeric references" <| fun _ ->
            let env = Env.Create()
            let cases =
                [ "sec(0.5)", 1.0 / System.Math.Cos 0.5
                  "csc(0.5)", 1.0 / System.Math.Sin 0.5
                  "cot(0.5)", 1.0 / System.Math.Tan 0.5
                  "asin(0.5)", System.Math.Asin 0.5
                  "acos(0.5)", System.Math.Acos 0.5
                  "atan(0.5)", System.Math.Atan 0.5
                  "atan2(1, 2)", System.Math.Atan2(1.0, 2.0)
                  "asec(2)", System.Math.PI / 3.0
                  "acsc(2)", System.Math.PI / 6.0
                  "acot(2)", System.Math.Atan 0.5
                  "sinh(0.5)", System.Math.Sinh 0.5
                  "cosh(0.5)", System.Math.Cosh 0.5
                  "tanh(0.5)", System.Math.Tanh 0.5
                  "sech(0.5)", 1.0 / System.Math.Cosh 0.5
                  "csch(0.5)", 1.0 / System.Math.Sinh 0.5
                  "coth(0.5)", 1.0 / System.Math.Tanh 0.5
                  "asinh(0.5)", System.Math.Asinh 0.5
                  "acosh(2)", System.Math.Acosh 2.0
                  "atanh(0.5)", System.Math.Atanh 0.5
                  "acsch(0.5)", System.Math.Asinh 2.0
                  "acoth(2)", System.Math.Atanh 0.5
                  "abs(-7/2)", 3.5
                  "factorial(6)", 720.0
                  "gamma(5)", 24.0
                  "lngamma(5)", System.Math.Log 24.0
                  "erf(1)", 0.8427007929497149
                  "log10(2)", System.Math.Log10 2.0
                  "min(7, -3, 2)", -3.0
                  "max(7, -3, 2)", 7.0
                  "choose(6, 2)", 15.0 ]
            for input, expected in cases do
                match parseIn env input |> eval env with
                | PureExpression value ->
                    match Expression.toFloat value with
                    | Some actual ->
                        Expect.isTrue (abs (actual - expected) <= 1e-9 * max 1.0 (abs expected)) $"{input}: expected {expected}, got {actual}"
                    | None -> failtestf "Expected numeric value for %s, got %s" input ((PureExpression value).PrettyPrint())
                | other -> failtestf "Expected pure expression for %s, got %A" input (other.PrettyPrint())

        testCase "defining a reserved scalar builtin name is refused" <| fun _ ->
            let env = Env.Create()
            Expect.equal (run env "sec(x) = 99", run env "sec(0)") ("sec(x) = 99", "1") "sec(x) = 99 stays an equation and sec remains builtin"

        testCase "sec(0) evaluates as a call while 5 sec stays a quantity" <| fun _ ->
            let env = Env.Create()
            Expect.equal (run env "sec(0)") "1" "sec(0) is a function call"
            Expect.equal (run env "5 sec") "5 sec (Time)" "5 sec stays a quantity"
            Expect.equal (run env "0 |> sec") "1" "bare pipe step resolves to sec"
            Expect.stringContains (runOrFail env "min(3 m, 2 m)") "unit-bearing arguments are not supported" "min rejects units"

        testCase "factorial evaluates non-negative integers, rejects invalid numbers and preserves symbols" <| fun _ ->
            let env = Env.Create()
            Expect.equal (run env "factorial(5)") "120" "factorial(5)"
            Expect.equal (run env "factorial(0)") "1" "factorial(0)"
            Expect.equal (runOrFail env "factorial(-1)") "factorial needs a non-negative integer" "negative integer rejected"
            Expect.equal (runOrFail env "factorial(1/2)") "factorial needs a non-negative integer" "fractional number rejected"
            Expect.equal (run env "factorial(n)") "n!" "symbolic argument keeps Fac"
            let timedEnv = Env.Create((fun () -> System.DateTimeOffset.UtcNow), System.TimeZoneInfo.Utc, System.TimeSpan.Zero)
            Expect.equal (run timedEnv "factorial(1000000)") "(1000000)!" "timed-out factorial returns held Fac"
            Expect.equal (runOrFail timedEnv "factorial(-1)") "factorial needs a non-negative integer" "invalid factorial still fails under zero limit"

        testCase "variables and unit definitions occupy separate namespaces" <| fun _ ->

            let env = Env.Create()
            ignore (run env "y <- x + 1")
            ignore (run env "defunit: x")
            Expect.equal (run env "y") "x + 1" "y stays symbolic across defunit: x"
            Expect.equal (run env "x") "x" "fresh bare x stays symbolic after defunit: x"
            ignore (run env "x <- 5")
            Expect.equal (run env "y") "6" "x <- 5 updates live y"
            ignore (run env "undef unit x")
            Expect.equal (run env "2x") "2 x" "2x reintroduces custom unit x with quantity 2"
            Expect.equal (run env "2 x") "2 x" "2 x matches 2x after undef unit x"

            Expect.equal (run env "2*x") "10" "2*x multiplies scalar binding"
            ignore (run env "x <- 7")
            Expect.equal (run env "y") "8" "x <- 7 updates live y"
            ignore (run env "g(t) = t + 1")
            Expect.equal (run env "map(g, [1; 2])") "[2; 3]" "bare callback resolves function g"

        testCase "parameter, variable, unit m and trailing unit division stay distinct" <| fun _ ->
            let env = Env.Create()
            ignore (run env "m <- 4")
            ignore (run env "f(m) = m m")
            Expect.equal (run env "f(3) : cm") (run env "300 cm : cm") "parameter m supplies quantity before meter unit"
            let env2 = Env.Create()
            ignore (run env2 "m <- 3")
            Expect.equal (run env2 "m m : cm") (run env2 "300 cm : cm") "outer m supplies quantity before meter unit"
            Expect.equal (run env2 "3 kg / m") (run env2 "3 kg / 1 m") "trailing unit division uses unit meter"
            Expect.equal (run env2 "(3 kg) / m") (run env2 "1 kg") "parenthesized quantity divides by variable m"
            let env3 = Env.Create()
            ignore (run env3 "u <- 3")
            Expect.equal (run env3 "3 kg / u") (run env3 "1 kg") "undefined unit u lets trailing division use variable u"
            let env4 = Env.Create()
            ignore (run env4 "defunit: u")
            ignore (run env4 "u <- 3")
            Expect.equal (run env4 "3 kg / u") (run env4 "3 kg / 1 u") "defined custom unit u takes trailing division as unit"
    ]