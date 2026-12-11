# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the PPT communication value multiplicative when at least one channel is copositive?

## Original statement

    Let $A_1,A_2,B_1,B_2$ be arbitrary nonzero finite-dimensional complex Hilbert spaces. For every pair of completely positive trace-preserving maps $\mathcal M\colon\mathcal L(A_1)\to\mathcal L(B_1)$ and $\mathcal N\colon\mathcal L(A_2)\to\mathcal L(B_2)$, assume that at least one of $T_{B_1}\circ\mathcal M$ and $T_{B_2}\circ\mathcal N$ is completely positive, where $T_{B_i}$ is matrix transposition in a fixed orthonormal basis of $B_i$. Is it always true that
    $$
    \operatorname{cv}_{\mathrm{PPT}}(\mathcal M\otimes\mathcal N)
    =\operatorname{cv}_{\mathrm{PPT}}(\mathcal M)\,\operatorname{cv}_{\mathrm{PPT}}(\mathcal N)?
    $$
    For the product channel, the input is $A_1\otimes A_2$ and the output is $B_1\otimes B_2$.

## Source or original work

    Eric Chitambar, Ian George, Brian Doolittle, and Marius Junge, The Communication Value of a Quantum Channel, first arXiv version, September 2021. The authors pose the question on page fourteen in Section Seven, subsection A, immediately after Corollary Six. The primal program is on the same page in Equation One Hundred Two, and the Choi convention is in Section Two on page three.

## Definitions and assumptions

    For a channel $\mathcal Q\colon\mathcal L(A)\to\mathcal L(B)$, use the unnormalized Choi matrix $J_{\mathcal Q}=\sum_{i,j} E_{ij}\otimes\mathcal Q(E_{ij})$, with $E_{ij}=|i\rangle\langle j|$ in a fixed orthonormal basis of $A$. Then $J_{\mathcal Q}\succeq 0$ and $\operatorname{Tr}_B J_{\mathcal Q}=I_A$. Write $\Gamma_B=\operatorname{id}_{\mathcal L(A)}\otimes T_B$ for partial transpose on the output. A channel is copositive here precisely when $\Gamma_B(J_{\mathcal Q})\succeq 0$. Its positive-partial-transpose relaxation is
    $$
    \operatorname{cv}_{\mathrm{PPT}}(\mathcal Q)
    =\max\left\{\operatorname{Tr}[J_{\mathcal Q}\Omega]\ \middle|\ 
    \Omega\succeq 0,\ \Gamma_B(\Omega)\succeq 0,\ \operatorname{Tr}_A\Omega=I_B\right\}.
    $$
    The optimization is over all operators $\Omega$ on $A\otimes B$, with $\succeq 0$ denoting positive semidefiniteness.
