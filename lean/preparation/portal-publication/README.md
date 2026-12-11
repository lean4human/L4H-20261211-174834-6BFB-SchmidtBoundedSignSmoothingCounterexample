# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A bounded counterexample to both parts of Schmidt’s sign-smoothing theorem

## Original statement

    For every positive integer $n$, take
    $$
    f(n)=2\bigl(1+4\,\mathbf{1}_{2\mid n}\bigr).
    $$
    Its exact range is $\{2,10\}$, with $f(1)=2$ and $f(2)=10$. In particular, $f(n)\ge 1$ on the positive integers. For every $n\ge 3$, it satisfies
    $$
    f(n)\le 10|q^*(n)|.
    $$
    For every positive cutoff $N$, each of the sequences $c_1[f^{-1}](n)$ and $(-1)^n c_2[f^{-1}](n)$ takes a strictly positive value and a strictly negative value at indices $n\ge N$.
    
    With the paper’s sign convention, this same input violates both of Schmidt’s eventual sign assertions. For every positive $N$ there is an $n\ge N$ with
    $$
    \operatorname{sgn}\bigl(c_2[f^{-1}](n+1)\bigr)
    \ne -\operatorname{sgn}\bigl(c_2[f^{-1}](n)\bigr),
    $$
    which gives failure of part (A). For every positive $N$ there are $m,n\ge N$ with
    $$
    \operatorname{sgn}\bigl(c_1[f^{-1}](m)\bigr)
    \ne \operatorname{sgn}\bigl(c_1[f^{-1}](n)\bigr),
    $$
    which gives failure of part (B).

## Source or original work

    Maxie Dion Schmidt, Magic Partition Functions: Sign Smoothing Convolutions with Dirichlet Invertible Arithmetic Functions, arXiv:2603.06890v1, 2026. Theorem One dot Four, parts A and B, on page three. Definitions One dot One and One dot Three on pages two and three give the kernels and transforms. The fixed Trureturing correction dossier gives the elementary dyadic proof.

## Definitions and assumptions

    For real-valued functions on the positive integers, the Dirichlet convolution is
    $$
    (f*g)(n)=\sum_{d\mid n}f(d)g(n/d).
    $$
    Write $g=f^{-1}$ for the Dirichlet inverse, characterized by $f*g=g*f=\delta_1$, where $\delta_1(n)=\mathbf{1}_{n=1}$.
    
    For $n\ge 0$, define the kernels by formal power-series coefficients
    $$
    P(z)=\prod_{m\ge 1}(1+z^m),\qquad
    q(n)=[z^n]P(z),\qquad q^*(n)=[z^n]P(z)^{-1}.
    $$
    The two transforms at a positive integer $n$ are
    $$
    c_1[g](n)=\sum_{j=1}^{n}g(j)q(n-j),\qquad
    c_2[g](n)=\sum_{j=1}^{n}g(j)q^*(n-j).
    $$
    Use Schmidt’s sign convention $\operatorname{sgn}(x)=-1$ for $x<0$ and $\operatorname{sgn}(x)=+1$ for $x\ge 0$. Interpret the printed hypothesis $f(n)\ll q^*(n)$ as the magnitude bound $|f(n)|\le C|q^*(n)|$ for a positive constant $C$ and all sufficiently large $n$.
