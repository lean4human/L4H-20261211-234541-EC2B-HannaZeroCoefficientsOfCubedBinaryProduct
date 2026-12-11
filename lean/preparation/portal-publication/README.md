# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s conjecture on the zero coefficients of OEIS A373308

## Original statement

    Define the integers $a(n)$ by
    $$\sum_{n\ge 0} a(n)x^n=\prod_{j\ge 0}(1-x^{2^j})^3.$$
    Let $b(k)$ be the term of index $k$ in OEIS A000695, the increasing sequence of finite sums of distinct powers of four with nonnegative integer exponents. The empty sum gives $b(0)=0$.
    
    Hanna conjectured that for every integer $n\ge 0$,
    $$a(n)=0\quad\Longleftrightarrow\quad\exists\, k\in\mathbb{Z}_{\ge 1}\quad n=3b(k)-1.$$

## Source or original work

    Paul D. Hanna, OEIS entry A373308, dated June 20, 2024. The third conjecture appears in the fourth paragraph of the Comments section.

## Definitions and assumptions

    The product is interpreted coefficientwise in the ring of formal power series over the integers. In degree $n$, only factors with $2^j\le n$ can affect the coefficient.
