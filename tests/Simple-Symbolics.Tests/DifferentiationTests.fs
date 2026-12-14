module SimpleSymbolics.Tests.DifferentiationTests

open Expecto
open MathNet.Symbolics
open MathNet.Symbolics.LinearAlgebra

[<Tests>]
let tests =
    testList "Coordinate derivatives" [
        testCase "coordinate derivatives preserve input order and add a down slot" <| fun _ ->
            let x = Expression.Symbol "x"
            let y = Expression.Symbol "y"
            let coordinates = Vector [y; x]
            coordinates.InternalFormat <- VectorFormat.Column
            let firstComponent = x ** 2 * y
            let components = Vector [firstComponent; x - y; 3Q * y]

            let differential = Differentiation.differential coordinates firstComponent
            let jacobian = Differentiation.jacobian coordinates components
            let firstRow = [|x ** 2; 2Q * x * y|]

            Expect.equal differential.InternalFormat VectorFormat.Row "the coordinate slot is down"
            Expect.equal differential.AsArray firstRow "the differential follows the coordinate order"
            Expect.equal jacobian.AsArray
                [|firstRow; [|-1Q; 1Q|]; [|3Q; 0Q|]|]
                "rows follow components and columns follow coordinates"

        testCase "gradientWith raises the differential with the inverse polar metric" <| fun _ ->
            let r = Expression.Symbol "r"
            let theta = Expression.Symbol "theta"
            let metric = Matrix [|[|1Q; 0Q|]; [|0Q; r ** 2|]|]

            let gradient = Differentiation.gradientWith metric (Vector [r; theta]) (r ** 2 * sin theta)

            Expect.equal gradient.InternalFormat VectorFormat.Column "the gradient slot is up"
            Expect.equal gradient.AsArray [|2Q * r * sin theta; cos theta|] "g^rr df/dr and g^θθ df/dθ"

        testCase "gradientWith inverts a one-dimensional metric" <| fun _ ->
            let x = Expression.Symbol "x"

            let gradient = Differentiation.gradientWith (Matrix [|[|2Q|]|]) (Vector [x]) x

            Expect.equal gradient.AsArray [|1Q / 2Q|] "g^xx = 1/2 times dx/dx = 1"
    ]
