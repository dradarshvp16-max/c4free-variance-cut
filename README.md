# The $C_4$-Free Variance–Cut Law on $q^2$ Vertices

[![Lean 4](https://img.shields.io/badge/Lean-4.37.1-blue.svg)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.1-blue.svg)](https://github.com/lean-lang.org/lean4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only-brightgreen.svg)](#build--verification)

A **Lean 4.37.1** formalization and **5-page PDF paper** ([`paper/main.pdf`](paper/main.pdf)) on $q$-regular $C_4$-free simple graphs on $q^2$ vertices ($q \ge 4$ even), motivated by monotonicity drops in **Erdős Problem #85** and the binary-square hypothesis **A-REG** ($q = 2^k$, $n = 4^k$).

## Main Results

For any $q$-regular $C_4$-free graph $G$ on $n = q^2$ vertices with adjacency matrix $A$, the **missing-pair graph** $H$ ($uv \in E(H)$ iff $u \neq v$ have no common neighbor in $G$) has adjacency matrix $B := (q - 1)I + J - A^2$ and is $(q - 1)$-regular. We prove:

1. **Master Variance–Cut Law:** For every $S \subseteq V(G)$ of size $s$, $\sum_{v \in V(G)} (d_S(v) - s/q)^2 = e_H(S, V \setminus S)$.
2. **Modular Isoperimetric Floor & Component Quantization:** For $s = qc + r$ ($0 \le r < q$), $e_H(S, V \setminus S) \ge r(q - r)$, forcing every component $C$ of $H$ to have size $qc$ with $d_C(v) = c$ everywhere.
3. **Universal Size-$q$ Defect Elimination ($c = 1$):** For every even $q \ge 4$, $H$ cannot contain a size-$q$ component (eliminating $15$ of the $22$ defect partitions of $8$ at $n = 64$).
4. **Pair-Packing Independence Bound:** $s^2 + (q-1)s \le q^2(q-1) - \frac{2(q^2 - s)}{s}e_H(I)$ for independent sets $I$, giving $\alpha(G_{16}) \le 5$ (sharp) and $\alpha(G_{64}) \le 17 < 20.39$ (beating Hoffman), so $\chi \ge 4$.
5. **Neighborhood Triangle–Defect Coupling & Witness $G_{16}$:** $N_G(v)$ is independent in $H$, and an explicit $4$-regular $C_4$-free witness $G_{16}$ on $\mathbb{Z}_8 \sqcup \mathbb{Z}_8$ achieves $\alpha(G_{16}) = 5$.
6. **Order-$64$ Obstructions:** Universal non-bipartiteness ($q \ge 2$), $32 \sqcup 32$ cut bounds ($35 \le e_G(A) \le 93$), bipartite defect floor $c \ge 2$, plus paper-only eliminations of $PG(2,8)\setminus L$ matching repairs, $H \cong 8K_8$, symmetric/skew-symmetric difference-matrix shift planes over order-$8$ abelian groups, all order-$64$ Cayley graphs with $|[\Gamma,\Gamma]| \le 4$, $D_{64}/Q_{64}/SD_{64}$, $2$-step nilpotent quotients $\mathbb{F}_2^3$, and $UT(4,\mathbb{F}_2)$.

## Lean 4 Verification Map

All theorems below compile with **zero `sorry`s** under `autoImplicit = false` and `relaxedAutoImplicit = false`:

| Result | File | Lean 4 Declaration (`C4FreeVarianceCut.*`) |
|---|---|---|
| $(q-1)$-regularity of $H$ | `Basic.lean` | `missingPairGraph_isRegular` |
| Master Variance–Cut Law | `VarianceCut.lean` | `variance_cut_int` |
| Modular cut floor $r(q - r)$ | `VarianceCut.lean` | `modular_cut_lower_bound` |
| Component quantization ($q \mid \|C\|$) | `VarianceCut.lean` | `component_quantization` |
| Universal $c = 1$ elimination | `DefectSizeOne.lean` | `no_size_q_component` |
| Independence bounds ($\alpha \le 5, 17$) | `Independence.lean` | `indep_bound`, `alpha_le_5_of_q4`, `alpha_le_17_of_q8` |
| Neighborhood coupling | `Independence.lean` | `neighborFinset_indep_in_H`, `neighborFinset_zero_into_H_neighbor` |
| Witness $G_{16}$ checks | `Witness16.lean` | `G16_regular`, `G16_c4free`, `G16_alpha_le_5`, `G16_variance_check_S4` |
| Non-bipartiteness, $32\sqcup 32$ cut, $c \ge 2$ | `Order64.lean` | `not_bipartite_of_q_sq`, `cut_balance_32_32`, `bipartite_defect_c_ge_2` |

## Build & Verification

Run `lake build && lake env lean Verify.lean`. Every theorem in `Verify.lean` uses only `[propext, Classical.choice, Quot.sound]`.

To rebuild [`paper/main.pdf`](paper/main.pdf), run `pdflatex -interaction=nonstopmode -output-directory=paper paper/main.tex` twice.

## Open Frontier

Resolving the full **A-REG** ($k = 3$) existence question at $n = 64$ remains open across the $7$ defect partitions (`[8], [6,2], [5,3], [4,4], [4,2,2], [3,3,2], [2,2,2,2]`) in asymmetric topologies and non-$2$-step order-$64$ Cayley groups with $|[\Gamma,\Gamma]| \in \{8, 16\}$.
