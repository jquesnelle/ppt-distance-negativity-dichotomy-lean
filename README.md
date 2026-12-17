# The Rectangular-Square Dichotomy Between Negativity and Partial-Transpose Trace Distance to the PPT Set (Lean 4)

Standalone Lean 4 (`v4.36.0`) Palomar formalization accompanying [NousResearch/math-and-science (`ppt_distance_negativity_dichotomy`)](https://github.com/NousResearch/math-and-science/tree/dbdd2e5cf1732a55d82a999772d93e2fbc8a0c4c/ppt_distance_negativity_dichotomy).

## Exported Theorems (`Challenge.lean` verified by `Solution.lean`)

All eight exported theorems in namespace `PPTDistanceDichotomy` are verified using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and accepted by `lake comparator` (`nanoda` + Lean default kernel):

1. `PPTDistanceDichotomy.universal_upper_refined` — For every bipartite state $R$ on finite $I \times J$ with $d = \min(|I|, |J|)$, $D_{\mathrm{PT}}(R) \le \frac{d N(R)(1 + N(R))}{1 + d N(R)}$.
2. `PPTDistanceDichotomy.exact_sharp_constant_rect` — For every $m, n \ge 2$ with $m \ne n$, $c(m, n) = \min(m, n)$ and no state with $N(R) > 0$ attains the supremum.
3. `PPTDistanceDichotomy.square_constant_bounds` — For every $m \ge 2$, $m - 1 \le c(m, m) \le m$ and every square state with $N(R) > 0$ satisfies $D_{\mathrm{PT}}(R)/N(R) < m$.
4. `PPTDistanceDichotomy.square_sharp_separation` — For every $m \ge 2$, $c(m, m) \le b_m < m$ where $b_m = m - 1 + t_m^2$ and $t_m = (\sqrt{m^2 + 2m - 1} - (m - 1))/2$.
5. `PPTDistanceDichotomy.ppt_floor_hard_barrier` — For every $m \ge 2$, every Hermitian $Q$ on $\mathrm{Fin}\,m \times \mathrm{Fin}\,m$ with $Q^\Gamma \ge 0$, $Q \ge |\Phi_m\rangle\langle\Phi_m|$, and $Q \ge \alpha I$ satisfies $\mathrm{Re}\,\mathrm{tr}(Q) - \alpha \ge m - \frac{1}{m+1}$.
6. `PPTDistanceDichotomy.sharp_two_qubit` — $c(2, 2) = 1$.
7. `PPTDistanceDichotomy.pure_opt_eq_neg` — Every pure state $|x\rangle\langle x|$ on finite $I \times J$ satisfies $D_{\mathrm{PT}} = N$.
8. `PPTDistanceDichotomy.rank_two_counterexample_strict_comparison` — On $\mathbb{C}^2 \otimes \mathbb{C}^3$, the explicit rank-2 state `witnessRho (1/4)` satisfies $N > 0$ and $D_{\mathrm{PT}}/N > 271/200 > 48 - 8\sqrt{34}$.

## Reproducing Locally

```bash
lake exe cache get
lake build
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```
