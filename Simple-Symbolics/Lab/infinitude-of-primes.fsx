(*** hide ***)
#r "nuget: Simple-Symbolics, 0.9.4"

open MathNet.Symbolics
open MathNet.Symbolics.Utils
open MathNet.Symbolics.NumberProperties
open Core
open Core.Vars
open MathNet.Symbolics.Equations

setLatex ()

let check label condition =
    if condition then
        printfn "  [ok] %s" label
    else
        failwithf "STEP FAILED: %s" label

(**
# Euclid's Theorem: There Are Infinitely Many Primes

Suppose you have a finite list of primes. Multiply them all together and add one;
call the result $N$. We will see that $N$ always points to a prime the list left
out — so no finite list can hold every prime.

Two observations do all the work:

  1. None of the primes on the list divides $N$ — each leaves remainder $1$.
  2. $N > 1$, so $N$ has a prime divisor $q$. By (1), $q$ is not on the list.

We first watch this happen on a concrete list, then prove both observations in
general.

## A concrete case

Take the primes up to $13$:
*)

let primes = primeSeive 13 |> Seq.sort |> Seq.toList
let bigN = (primes |> List.map bigint |> List.reduce (*)) + 1I

(*** define-output:wlist ***)
primes
(*** include-it:wlist ***)

(**
Multiply them and add one: $N = 30031$.

Recall what it means to divide one whole number by another. Dividing $N$ by $d$ means
finding how many whole copies of $d$ fit inside $N$, with some amount left over:
$N = d \cdot (\text{quotient}) + (\text{remainder})$, where the remainder is smaller
than $d$. The number $d$ *divides* $N$ exactly when that remainder is $0$.

Here the remainder always turns out to be $1$, and it is worth seeing why. $N$ was built
as $30031 = 30030 + 1$, where $30030 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ is the
product of the whole list. Every prime on the list is one of those factors, so each one
divides $30030$ evenly, with nothing left over. The extra $1$ we added is then all that
remains — no matter which listed prime we divide by.

Take $d = 2$. Setting $2$ aside, the remaining factors are $3, 5, 7, 11, 13$; their
product is how many times $2$ fits into $30030$:
*)

(*** define-output:others ***)
[ Instr(Expression.fullSimplify, "multiply out") ]
|> expressionTrace (
    primes
    |> List.filter ((<>) 2)
    |> List.map (bigint >> Expression.FromInteger >> hold)
    |> List.reduce (*)
)
(*** include-it:others ***)

(**
So $2$ fits into $30030$ exactly $15015$ times, giving $30030 = 2 \cdot 15015$, and $N$
is one more than that:
*)

(*** define-output:wex ***)
Expression.FromInteger bigN
<=> Expression.FromInteger 2I * hold (Expression.FromInteger(bigN / 2I)) + 1Q
(*** include-it:wex ***)

(**
The remainder is $1$, not $0$, so $2$ does not divide $30031$. The same is true for every
prime on the list — each one divides $30030$ evenly, so the $+1$ is always left behind.
Here is each prime $d$ alongside the remainder when $N$ is divided by it:
*)

(*** define-output:wrem ***)
[ for p in primes -> string p, Expression.FromInteger(bigN % bigint p) ]
(*** include-it:wrem ***)

(**
Every leftover is $1$ — never $0$ — so no prime on the list divides $N$. But $N$ is
bigger than $1$, so it factors into primes. Factor it:
*)

(*** define-output:wfac ***)
Expression.FromInteger bigN
<=> (primeFactorsExpr (Expression.FromInteger bigN) |> Option.get)
(*** include-it:wfac ***)

(**
$30031 = 59 \cdot 509$. Both factors are prime, and neither is among
$2, 3, 5, 7, 11, 13$. Starting from a list of primes we produced two *new* primes:
the list was incomplete.

Nothing here depended on the choice of list. The next two sections show the same
two observations hold for *any* finite list.
*)

(*** hide ***)
for p in primes do
    check (sprintf "%d leaves remainder 1 in N" p) (bigN % bigint p = 1I)

for q in [ 59; 509 ] do
    check (sprintf "%d is prime" q) (primeSeive q |> Seq.contains q)
    check (sprintf "%d is not on the list" q) (not (List.contains q primes))

(**
## Observation 1: no prime on the list divides $N$

Single out one prime $d$ from the list and let $m$ be the product of all the others.
The product of the whole list is then $d\,m$, so

$$N = d\,m + 1.$$

Subtract $d\,m$ from both sides to read off the remainder:
*)

(*** define-output:rem ***)
[ Equation.Instr("subtract $d\\,m$ from both sides", (fun expr -> expr - d * m)) ]
|> equationTrace (N <=> d * m + 1Q)
(*** include-it:rem ***)

(**
The remainder is $1$, never $0$, so $d$ does not divide $N$. Seen another way, divide
through by $d$:
*)

(*** define-output:quot ***)
[ Equation.Instr("divide both sides by $d$", (fun expr -> expr / d))
  Equation.Instr("split the quotient", Algebraic.expand) ]
|> equationTrace (N <=> d * m + 1Q)
(*** include-it:quot ***)

(**
The quotient is $m + \tfrac{1}{d}$: a whole number $m$ plus $\tfrac{1}{d}$, which is
not an integer because $d \geq 2$. Either way, $d \nmid N$. Since $d$ and $m$ stood for
*any* prime on the list and the product of the rest, this holds for a list of any
length.

## Observation 2: $N$ has a prime divisor

Because $N > 1$, it has a prime divisor. This is true of every integer greater than
$1$, and it is worth proving, by strong induction on the number $k$.

*Claim.* Every integer $k \geq 2$ has a prime divisor.

*Base.* $k = 2$ is prime, and $2$ divides $2$.

*Step.* Assume the claim for all integers from $2$ up to $k - 1$. If $k$ is prime,
then $k$ divides $k$ and we are done. Otherwise $k$ is composite, say $k = a\,b$ with
$2 \leq a < k$. The induction hypothesis applies to $a$, giving it a prime divisor
$q$, so $a = q\,c$. Substitute that into $k = a\,b$ and divide by $q$:
*)

(*** define-output:ind ***)
[ Equation.Instr("induction hypothesis: $a = q\\,c$", replaceSymbolWith (q * c) a)
  Equation.Instr("divide both sides by $q$", (fun expr -> Algebraic.expand (expr / q))) ]
|> equationTrace (k <=> a * b)
(*** include-it:ind ***)

(**
The quotient $\tfrac{k}{q} = c\,b$ is a whole number, so $q$ divides $k$ — and $q$ is
prime. Each composite case replaces $k$ by the strictly smaller $a$, so the descent
cannot continue forever; it always lands on a prime. (Concretely, this is the descent
that turned $30031$ into $59 \cdot 509$ above.) That proves the claim for every
$k \geq 2$.

## Putting it together

Start with any finite list of primes and form $N = (\text{their product}) + 1$. Then
$N \geq 2$, so by Observation 2 it has a prime divisor $q$. If $q$ were on the list,
Observation 1 would make its remainder in $N$ equal to $1$ — but $q$ divides $N$, so
that remainder is $0$. Since $1 \neq 0$, the prime $q$ is not on the list.

Every finite list of primes therefore omits a prime. No finite list can contain them
all:

> **There are infinitely many primes.** $\blacksquare$
*)

(*** hide ***)
let _ =
    let r, _ =
        [ Equation.Instr("", (fun e -> e - d * m)) ] |> equationTrace (N <=> d * m + 1Q)

    check "Observation 1: N - d*m = 1" (r.Right = 1Q)

let _ =
    let r, _ =
        [ Equation.Instr("", replaceSymbolWith (q * c) a)
          Equation.TraceOp(fun e -> Algebraic.expand (e / q)) ]
        |> equationTrace (k <=> a * b)

    check "Observation 2: k/q = c*b" (r.Right = b * c)

check "1 <> 0" (1Q <> 0Q)
printfn "\nAll steps verified."
