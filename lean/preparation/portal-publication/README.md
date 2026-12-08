# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s modulo 5 conjecture for OEIS A232695

## Original statement

    Let $A(x)$ be the rational formal power series specified by
    $$A(0)=1,\qquad A^{\prime}(x)=A\!\left(x\bigl(A^{\prime}(x)\bigr)^5\right).$$
    For its exponential generating function coefficients $a(n)=n!\,[x^n]A(x)$, prove that each $a(n)$ is an integer and that
    $$a(n)\equiv 1\pmod{5}\qquad\text{for every }n\ge 0.$$

## Source or original work

    Paul D. Hanna, OEIS A232695 (2013). OEIS A232695, first conjecture in COMMENTS (%C), “a(n) == 1 (mod 5) for n>=0.” The Name (%N) gives the normalized equation and the Offset (%O) starts at zero.

## Definitions and assumptions

    Work in $\mathbb{Q}[[x]]$, with the formal derivative and formal composition. The factor $x$ makes the constant coefficient of the substituted argument zero. The normalization $A(0)=1$ determines a unique formal solution by recursion on degree. The index $n$ is a nonnegative integer, and $[x^n]$ extracts the ordinary coefficient of degree $n$. Lean requires a normalized series and an integer sequence whose rational casts equal the factorial-normalized coefficients in every degree.
