# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum and maximum degrees of complementary diminished Sombor index maximizers

## Original statement

    For a finite simple graph $G$, let $d_G(v)$ be the degree of a vertex $v$ and let $E(G)$ be the set of unordered edges. The complementary diminished Sombor index is
    $$
    \operatorname{CDSO}(G)=\sum_{\{u,v\}\in E(G)}
      \frac{\sqrt{d_G(u)^2+d_G(v)^2}}{\max\{d_G(u),d_G(v)\}}.
    $$
    The cyclomatic number of $G$ is the minimum number of edges that must be removed to make it acyclic.
    
    For each order $n$ and cyclomatic number $\ell$ with $\ell\ge 2$ and $n>5(\ell-1)$, must every connected graph $G$ that maximizes $\operatorname{CDSO}$ among all connected simple graphs of that order and cyclomatic number have both its minimum degree $\delta(G)$ and its maximum degree $\Delta(G)$ in $\{2,3\}$?

## Source or original work

    Abeer M. Albalahi, Shibsankar Das, Akbar Ali, Jayjit Barman, and Amjad E. Hamza. On the hyperbolic Sombor index and its counterpart. Discrete Mathematics Letters 16 (2025), 108–115. DOI 10.47443/dml.2025.176. Section 4, Conjecture 4.2, the complementary diminished Sombor index maximization branch, page 115. The index is defined on page 109 and the cyclomatic number on page 115.

## Definitions and assumptions

    The parameters $n$ and $\ell$ are natural numbers with $\ell\ge 2$ and $n>5(\ell-1)$. The graph $G$ is finite, simple and connected, has $n$ vertices, and has cyclomatic number $\ell$. For every finite connected simple graph $H$ on $n$ vertices of cyclomatic number $\ell$, require $\operatorname{CDSO}(H)\le\operatorname{CDSO}(G)$. This condition includes all tied maximizers.
