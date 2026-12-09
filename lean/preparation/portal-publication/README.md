# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equality in Beatty–Stilck França Eq. (62) for the order-one trace-ground quantum Wasserstein distance

## Original statement

    Let $n\ge 1$, and let $\rho,\sigma$ be positive semidefinite trace-one matrices on $\mathbb C^n$. For a vector $z$ write $P_z=zz^*$. For unit vectors $x,y$, use the normalized trace distance on pure states
    $$
    d(x,y)=\tfrac12\|P_x-P_y\|_1=\sqrt{1-|\langle x,y\rangle|^2}.
    $$
    Let $W_1^d(\rho,\sigma)$ be the infimum of $\sum_j q_j d(x_j,y_j)$ over finite or countable families of unit-vector pairs and positive real weights $q_j$ with $\sum_j q_j=1$, $\sum_j q_jP_{x_j}=\rho$, and $\sum_j q_jP_{y_j}=\sigma$.
    
    Beatty and Stilck França ask when the double-dual lower bound in Eq. (62) is attained. For this ground, Proposition 26 identifies the double-dual norm with $\tfrac12\|\rho-\sigma\|_1$. Let $E_+$ and $E_-$ be the strict positive and negative spectral subspaces of $\Delta=\rho-\sigma$, respectively. Show that
    $$
    W_1^d(\rho,\sigma)=\tfrac12\|\Delta\|_1
    $$
    if and only if there are a single positive semidefinite matrix $R$, a nonnegative integer $m$, and, for each $1\le i\le m$, a real weight $w_i>0$, a real parameter $0<t_i\le1$, and unit vectors $u_i\in E_+$ and $v_i\in E_-$ such that
    $$
    \begin{aligned}
    \rho &= R + \sum_{i=1}^{m} w_i P_{a_i u_i+b_i v_i},\\
    \sigma &= R + \sum_{i=1}^{m} w_i P_{b_i u_i+a_i v_i},
    \qquad
    a_i=\sqrt{(1+t_i)/2},\quad b_i=\sqrt{(1-t_i)/2}.
    \end{aligned}
    $$
    Both projectors in each pair use the same complex vectors $u_i,v_i$. For $\rho=\sigma$, the certificate allows $m=0$ and $R=\rho$.

## Source or original work

    Emily Beatty and Daniel Stilck França, Order p quantum Wasserstein distances from couplings, arXiv:2402.16477v2 (11 March 2025), §IV.A, Proposition 23, Eq. (62) and the equality question on p. 15. The trace ground and the value of the double dual are in §V.B, Eqs. (81)–(82). Journal DOI 10.1007/s00023-025-01557-z.

## Definitions and assumptions

    All dimensions $n\ge1$ and all complex density matrices are allowed, including coincident and rank-deficient states. The trace norm $\|A\|_1$ is the sum of singular values. The square roots are real and all scalar coefficients act through their complex embeddings. Lean represents finite or countable plans by natural-number indices and uses weight zero for unused entries.
