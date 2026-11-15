# Evaluate round and sqrt for quantities

The compiled calculator now evaluates quantity calls to round and sqrt. Previously, round(2.5 kg) and sqrt(4 m^2) failed with invalid unit expression, although their scalar equivalents worked. The results now have physical values 3 kg and 2 m.

Every parsed unit literal now keeps its unit as the display basis, so 2.5 kg keeps kg. One kg has magnitude 1000 grams. Without the kg basis, the coefficient 2500 represents grams. Rounding 2500 to an integer gives 2500, so 2.5 kg would remain unchanged. The new Units.FromBasis function constructs one unit with the complete basis. Units.Round rounds the coefficient in that basis and reconstructs the physical value. Units.Create remains internal to the library. Square root uses the existing Units.Sqrt function to take the root of the value and its dimensions.

Existing addition keeps the left basis. Therefore round(2.5 kg + 100 g) rounds 2.6 in kg and gives 3 kg, while round(100 g + 2.5 kg) rounds 2600 in grams and gives 2600 g. A dimensionless result uses its physical scalar: round(250 cm / (1 m)) gives 3. Quantity precision must be a dimensionless exact integer from 0 through 15. Invalid precision produces an evaluation error before conversion to an integer.

Ordinary literals also keep their complete unit basis. This can affect later display choices outside function calls. Automatic display selection still chooses an equivalent unit, so a retained gram basis does not require grams in the output. The existing display smoke and the recorded ordinary calculator inputs produced identical output before and after the change.

Each builtin argument is evaluated once through the unit evaluator. Calls with dimensionless arguments reuse the scalar builtin implementation. The calculator retains the original live expression, so later bindings recompute quantity calls. Traversal is linear in the expression tree, apart from existing symbolic algebra and substitution costs. Other unit-bearing functions and quantity formatting modifiers remain separate work.

The focused checks passed on the working comparison and on the isolated code and test files. One 200-case property checks rounding against independent integer arithmetic through literals, bindings and a user function. Integration examples check scaled square roots, live recomputation, mixed bases, cancellation and precision refusal. The review record lists the exact builds, transcript inputs and comparison limits in [quantity-functions-reviews.md](../../quantity-functions-reviews.md).
