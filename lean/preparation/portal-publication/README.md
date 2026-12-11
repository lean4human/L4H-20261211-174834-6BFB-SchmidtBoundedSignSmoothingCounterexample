# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schmidt’s sign-smoothing theorem for Dirichlet inverses

## Original statement

    Let $f$ be any real-valued arithmetic function on the positive integers with $f(n)\ge1$ for every $n\ge1$. Suppose that $f(n)\ll q^*(n)$ as $n\to\infty$, in the magnitude sense that there are $C>0$ and $M\ge1$ such that $|f(n)|\le C|q^*(n)|$ for all $n\ge M$. Write $g=f^{-1}$ for its Dirichlet inverse. Schmidt’s Theorem 1.4 asserts both of the following.
    
    **(A)** There exists $N_A\ge1$ such that for every $n\ge N_A$,
    
    $$
    \operatorname{sgn}(c_2[g](n+1))=-\operatorname{sgn}(c_2[g](n)).
    $$
    
    **(B)** There exist $N_B\ge1$ and $s\in\{-1,+1\}$ such that for every $n\ge N_B$,
    
    $$
    \operatorname{sgn}(c_1[g](n))=s.
    $$

## Source or original work

    Maxie Dion Schmidt, Magic Partition Functions: Sign Smoothing Convolutions with Dirichlet Invertible Arithmetic Functions, arXiv:2603.06890v1 (2026). Page three, Theorem One point Four, parts A and B. Page two defines the two kernels, and page three defines the two convolutions.

## Definitions and assumptions

    The product of real-valued arithmetic functions is $(f*g)(n)=\sum_{d\mid n}f(d)g(n/d)$ for $n\ge1$. The unit is $\delta_1$, which equals one at one and zero elsewhere. Since $f(1)\ge1$, the unique inverse $g$ satisfies $f*g=g*f=\delta_1$.
    
    Define the two kernels coefficientwise by
    
    $$
    P(z)=\prod_{m\ge 1}(1+z^m),\qquad q(n)=[z^n]P(z),\qquad q^*(n)=[z^n]P(z)^{-1}\quad(n\ge0).
    $$
    
    For $n\ge1$, use the discrete convolutions
    
    $$
    c_1[g](n)=\sum_{j=1}^n g(j)q(n-j),\qquad
    c_2[g](n)=\sum_{j=1}^n g(j)q^*(n-j).
    $$
    
    The paper’s sign convention includes $\operatorname{sgn}(0)=+1$.
    
    $$
    \operatorname{sgn}(x)=
    \begin{cases}
    -1 & x<0,\\
    +1 & x\ge0.
    \end{cases}
    $$

## Source attribution

Authors: Maxie Dion Schmidt

Location: Version one of the arXiv paper, page three, Theorem One point Four, parts A and B. The kernels are in Definition One point One on page two and the convolutions are in Definition One point Three on page three.

Maxie Dion Schmidt stated the two general assertions as a theorem in his 2026 preprint. The fixed Trureturing dossier gives an elementary written refutation of both assertions using the same input with values two and ten. The dossier also cites issue 37562 for a Mellin argument using values two and four.

Previous manuscript commit: `0cebd622728255fe72864bcb55f0b52ba63e62ed`

## 中文题名

Schmidt 关于狄利克雷逆的符号平滑定理

## 中文题面

设 $f$ 是任意定义在正整数上的实值算术函数，且对每个 $n\ge1$ 都有 $f(n)\ge1$。假设 $f(n)\ll q^*(n)$（$n\to\infty$）。这里按绝对值理解增长条件，即存在 $C>0$ 和 $M\ge1$，使得每个 $n\ge M$ 都满足 $|f(n)|\le C|q^*(n)|$。记 $g=f^{-1}$ 为其狄利克雷逆。Schmidt 的定理 1.4 同时断言以下两项。

**(A)** 存在 $N_A\ge1$，使得对每个 $n\ge N_A$ 均有

$$
\operatorname{sgn}(c_2[g](n+1))=-\operatorname{sgn}(c_2[g](n)).
$$

**(B)** 存在 $N_B\ge1$ 和 $s\in\{-1,+1\}$，使得对每个 $n\ge N_B$ 均有

$$
\operatorname{sgn}(c_1[g](n))=s.
$$

## 中文假设

两个实值算术函数的狄利克雷卷积为 $(f*g)(n)=\sum_{d\mid n}f(d)g(n/d)$，其中 $n\ge1$。单位元 $\delta_1$ 在下标一取值一，在其余下标取零。由 $f(1)\ge1$，唯一的逆 $g$ 满足 $f*g=g*f=\delta_1$。

按幂级数系数定义两个核

$$
P(z)=\prod_{m\ge 1}(1+z^m),\qquad q(n)=[z^n]P(z),\qquad q^*(n)=[z^n]P(z)^{-1}\quad(n\ge0).
$$

对 $n\ge1$，使用如下离散卷积

$$
c_1[g](n)=\sum_{j=1}^n g(j)q(n-j),\qquad
c_2[g](n)=\sum_{j=1}^n g(j)q^*(n-j).
$$

论文的符号约定包含 $\operatorname{sgn}(0)=+1$。

$$
\operatorname{sgn}(x)=
\begin{cases}
-1 & x<0,\\
+1 & x\ge0.
\end{cases}
$$

## 中文来源说明

Maxie Dion Schmidt，《魔法分拆函数：狄利克雷可逆算术函数的符号平滑卷积》，arXiv:2603.06890v1（2026 年）。 第三页定理一点四的 A、B 两项。两个卷积核见第 2 页，两个离散卷积见第 3 页。

## Mathematical value

The assertion concerns whether positivity and the reciprocal-kernel growth bound suffice to force both eventual sign patterns of the same Dirichlet inverse.

## 中文价值说明

该断言检验正性与倒数核的增长上界能否同时决定同一狄利克雷逆的两种最终符号。
