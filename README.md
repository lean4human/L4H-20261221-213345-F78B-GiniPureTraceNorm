# Pure-state partial-transpose and realignment trace norms

## Original statement

For any normalized bipartite pure state with Schmidt probabilities $\lambda_i$, the two trace norms satisfy $\|\rho^{T_A}\|_1=\|R(\rho)\|_1=(\sum_i\sqrt{\lambda_i})^2$.

## Source or original work

Xue Yang, Yun-Tong Xu, Shao-Ming Fei, Ming-Xing Luo, Quantifying Entanglement Structure via Schmidt Uniformity: A Gini-Based Approach, arXiv first version, December 18, 2026. Page 5, Section III, Equation 24, pure-state trace norm identity.

## Definitions and assumptions

Both local dimensions are at least two. A normalized coefficient matrix specifies a pure branch. Its Gini value is one minus half the ordered sum of spectral absolute differences divided by the smaller local dimension minus one. The mixed value is the infimum over all finite pure-state ensembles reconstructing the density matrix. The trace norm is the sum of singular values.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section III. Lower bound on the Gini-Uniformity entanglement

https://arxiv.org/pdf/2612.30566v1

Paper 6b2971476e4c0d5aa85e2327 / 22 / trace-norm-lower-bound

SHA-256: eb01477c336868de2bd72a352e32ab1c2e91d8b16478320655b9320af2c6bb65

Page 5, Section III, Equation 24, pure-state trace norm identity

For the pure state $|\phi\rangle$, the trace norms of its partial transpose and its realigned matrix are given by $\|\rho^{T_A}\|_1=\|R(\rho)\|_1=(\sum_{i=1}^d\sqrt{\lambda_i})^2=1+2\sum_{i<j}\sqrt{\lambda_i\lambda_j}$ (24)
