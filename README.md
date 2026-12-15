# Simple-Symbolics

Simple Symbolics is a library built atop MathNet Symbolics. It is not meant to be a replacement for computer algebra systems. Such systems are largely automatic and quite heavyweight. This project intends to diverge a bit from typical CAS to look at what happens when you simply automate tedium and slightly augment a human? The manipulations are meant as much as possible to mirror what a human would do. The code can thus serve as a description of how humans typically approach these problems. Otherwise, it also provide tools that can be combined to do so. An example is indefinite integration. CAS systems can in instances give very unintuitive answers or otherwise fail to complete where a human could. Another difference is the intention to combine with basic logic programming and serve as a note taking tool when reading mathematical papers. This system will then augment the working memory for the reader but also (end goal) allow manipulation of some of the claims.

## Key Highlights

- **Human-Mirroring Heuristics**: Routines for integration and simplification that follow intuitive human-step patterns rather than just black-box algorithms.
- **Broad Mathematical Surface**: Includes exact solvers for cubics/quartics, Tropical algebra, symbolic linear algebra, and complex/quaternion logic.
- **Note-Taking & Augmentation**: Intended to be used as a "working memory" enhancer when reading mathematical papers or verifying symbolic claims.

## Logarithms and floating-point values

In the F# library, `Expression.Log` is base 10 and `Expression.Ln` is the
natural logarithm. For example, `Expression.Exp (Expression.Log (Expression.FromInt32 2))` is approximately `1.351249873`.
The separate `MathNet.Symbolics.NumberProperties.BigRational.log` function
computes a natural logarithm.

`BigRational.fromFloat64` converts the stored binary floating-point value to an
exact rational. For example, `BigRational.fromFloat64 0.1` gives
`3602879701896397/36028797018963968`, not the exact decimal fraction `1/10`.
An interval made from that rational encloses the stored float.

## Learn more

See **[Philosophy & Guide](PHILOSOPHY_AND_GUIDE.md)** for the project's philosophy,
its role as an augmentation tool for humans and LLMs alike, how it compares to a CAS
(SymPy, Mathematica) and to proof assistants (Lean, Rocq), and a guide to using it. It
links to a complete worked example: a self-checking, traced proof that
[there are infinitely many primes](Simple-Symbolics/Lab/infinitude-of-primes.fsx).

