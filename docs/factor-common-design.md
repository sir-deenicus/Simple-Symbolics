# Common-factor extraction

`factor(p)` with several variables extracts the rational coefficient and symbolic factors common to every expanded term. The calculator expands the argument before extraction. When only 1 is common, the call fails with `factor: no factor is common to every term; name one variable, as in factor(p, x)`. The calculator never returns the expansion as a substitute for a factorization.

| Input | Factorization |
|---|---|
| `a*43/40 + b*43/40 + d*43/40` | `43/40*(a + b + d)` |
| `a*3/2 + b*3/4` | `3/4*(2*a + b)` |
| `a/2 + b/3` | `(3*a + 2*b)/6` |
| `x^2*y + x*y^2` | `x*y*(x + y)` |
| `-2*a - 2*b` | `-2*(a + b)` |
| `a*sin(x) + b*sin(x)` | `(a + b)*sin(x)` |
| `a/x + b/x` | `(a + b)/x` |
| `x^2 + 2*x*y + y^2` | No common factor; error |
| `c*(a + b) + d*(a + b)` | No common factor after expansion; error |

The table describes expressions rather than exact printed strings. `Infix.format` in MathNet.Symbolic.Ext controls product order. The requested coefficient-first order is a separate formatter change; the extraction does not depend on that change.

`factor(n)` on an integer keeps prime factorization within int32 range and returns a larger integer unchanged. `factor(p)` with one variable and `factor(p, x)` retain rational-root factorization. Those paths split off rational linear factors and retain the remaining polynomial. They do not promise irreducible factorization over arbitrary coefficient fields.

## Shared extraction

One private function in `Simple-Symbolics/Algebraic.fs` takes a nonempty list of terms and returns shared symbolic factors with a signed rational coefficient. A grouped sum supplied as one list term remains one opaque factor.

Each term is split into its leading rational coefficient and remaining product factors. A number has no symbolic factors. A product without a leading number and any other expression have coefficient 1. Canonical MathNet sums contain no zero terms.

`NumberProperties.greatestCommonMeasure` computes the coefficient magnitude. For reduced rationals, the result is the gcd of numerators divided by the lcm of denominators. Therefore 3/2 and 3/4 give 3/4 independently of term order. The coefficient is negative only when every term coefficient is negative.

A positive integral power contributes its base and exponent. Other factors contribute themselves as an opaque base at exponent 1. Shared bases retain their minimum exponent. A bare `x` and `x^2` therefore share `x`. A symbolic power, negative power or square root matches only an identical opaque factor. The extraction does not calculate a polynomial gcd.

The intersection uses immutable lists. Numeric coefficients are kept outside the symbolic factor list. The extraction reconstructs each shared positive integral power as an ordinary expression.

## Public library operations

`Algebraic.commonFactor : Expression -> (Expression * Expression) option` consumes a canonical MathNet expression without expanding it. A sum yields `Some (factor, cofactor)` when the factor differs from 1. The cofactor is the sum of per-term quotients. The result satisfies `expand (factor * cofactor) = expand input`. Only 1 being common yields `None`.

A non-sum other than 1 yields `Some (input, 1)`. This includes zero, which requires no division. An input of 1 yields `None`.

`Algebraic.intersectAll : Expression list -> Expression list * BigRational` retains its public signature and the original list boundary. It returns the shared symbolic factors and the absolute rational coefficient. The empty-list input remains unsupported. Shared powers now appear in the factor list, and numeric coefficients no longer appear twice across the factor list and coefficient components.

| Term list | Result |
|---|---|
| `[a*b*c*(a+b); a+b]` | `([a+b], 1)` |
| `[a*x^2; b*x^3]` | `([x^2], 1)` |
| `[2*a; 2*b]` | `([], 2)` |

`Algebraic.consolidateSums2` preserves its input grouping. A non-sum or a sum with no common factor returns unchanged. A shared factor yields `Product [factor; Algebraic.expand cofactor]`. Division occurs before expansion of the cofactor, so `c*(a+b) + d*(a+b)` becomes `(a+b)*(c+d)` without uncancelled quotients.

The calculator and standalone script use `commonFactor` only for the multivariate branch of `factor`. The library operations share one extraction algorithm while retaining their distinct input and no-factor policies. `intersectAllSimple` and `consolidateSumsSimple` continue to ignore numeric coefficients.

## Caller effects and library choice

Existing consolidation callers receive corrected results for unequal rational coefficients, shared bases with unequal positive integral exponents, all-negative coefficients and grouped sum factors. The Lab examples retain their public calls. The orbital-mechanics expression `G*M*m*lim(1/R) - G*M*m/r` retains its shared `G*M*m` factor. Archived ProjectElysium notebook and derivation pipelines receive the corrections when their package reference is upgraded. Those archived documents have not been rerun.

MathNet.Symbolic.Ext's `Polynomial.commonFactors` and `commonMonomialFactors` use integer coefficients and omit shared factors inside some products without leading numeric coefficients. Those operations do not provide the required rational and bare-product behavior. `Rational.reduce` also uses that library code, so its repair is separate work. The local implementation reuses the existing rational `greatestCommonMeasure` and does not require an Ext package update. The subset-grouping operation `consolidateSumsBy` and coefficient-free `consolidateSumsSimple` have different contracts.

## Cost and verification

For n terms with at most k factors each, the intersection performs O(n*k^2) structural comparisons. Coefficient extraction requires n GCM steps on big rationals. Materialized term and factor lists use O(n*k) auxiliary space, excluding expression storage and bigint arithmetic. Cofactor construction performs n divisions simplified by MathNet. Lists suit the intended small factor lists and avoid an additional indexing structure.

The compiled `Common factor extraction` test list contains one FsCheck property configured for 200 cases. The independent model constructs a known rational and monomial factor. Distinct cofactor exponent vectors, nonzero integer coefficients with gcd 1 and a missing-variable witness for each variable establish the model's greatest factor. The property includes the unit-factor outcome and all-negative sign rule, compares the returned factor with the model and checks multiplication back to the expanded input.

Four example behaviors cover successful multivariate builtin dispatch with the 43/40 coefficient, both no-factor errors, unchanged univariate dispatch and unexpanded consolidation. The existing grouped-list Lab examples provide the separate public-boundary verification. Build and run results belong in the verification record for the reviewed commit.
