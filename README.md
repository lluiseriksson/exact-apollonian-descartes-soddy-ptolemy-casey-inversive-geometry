# Exact Apollonian–Descartes–Soddy Sphere Packings, Möbius–Darboux–Lie Inversive Cones, and Ptolemy–Casey–Pappus–Fuss Circle Geometry

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Scope:** Standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, `0 sorry`, core axioms only, 26/26 distinct source-matched axiom audit) + maximally hardened zero-float AST-audited SymPy & `pytest` (`ZERO_FLOAT_AST_CLEAN`, zero `/` or `/=` operators) + 35-digit `mpmath` visualization pipeline.

## Overview

This repository establishes a unified, division-free algebraic framework for classical circle/sphere packing geometry, Minkowski–Darboux–Lie inversive cones, and concyclic/bicentric closure theorems, with all 26 constituent theorems machine-checked over $\mathbb{Z}$ (and $\mathbb{Z}[i]$) in standalone zero-Mathlib Lean 4.36.0:

1. **Descartes–Soddy–Gosset Packings, Apollonian $O(3,1;\mathbb{Z})$, & Mod-12/Mod-24 Obstructions (Theorems 1–6):**
   - Exact $d=2$ Descartes Vieta involution & discriminant (`descartes_d2_vieta_involution_and_discriminant`), Lagarias–Mallows–Wilks Complex Descartes & mixed bilinear invariance (`complex_descartes_and_mixed_bilinear_invariance`), 3D Soddy–Gosset bowl-of-integers involution (`soddy_d3_sphere_involution_and_discriminant`), and universal all-$d$, all-$N$ cleared Soddy–Gosset involution (`all_d_soddy_gosset_cleared_involution`).
   - Unconditional parity and closed finite-state mod-12 / mod-24 congruence obstruction for the fundamental Apollonian gasket $(-1,2,2,3)$ (`apollonian_fundamental_mod12_mod24_obstruction`), proving every bend in the entire infinite orbit lies in $\{2, 3, 6, 11\} \pmod{12}$ ($\{2, 3, 6, 11, 14, 15, 18, 23\} \pmod{24}$).
   - Apollonian $O(Q_D;\mathbb{Z})$ matrix isometry ($Q_D^2 = 4I_4$) paired with the universal all-$N$ Coxeter–Wilker Gram operator inverse $(2I_N - J_N)((N-2)I_N - J_N) = 2(N-2)I_N$ (`apollonian_o31_matrix_isometry_and_coxeter_gram`).

2. **Darboux–Lie Polyspherical Cones $O(d+1,1)$ & $O(d+1,2)$, Sphere Inversion, Möbius & Apollonius Pencils (Theorems 7–11):**
   - All-$d$ Darboux polyspherical Minkowski isometry and tangency/orthogonality biconditionals (`all_d_darboux_polyspherical_inversive_distance`), all-$d$ Lie sphere oriented-contact null quadric (`all_d_lie_sphere_oriented_contact_null_cone`), all-$d$ cleared sphere inversion distance & cross-ratio invariance (`all_d_sphere_inversion_distance_and_cross_ratio`), Möbius complex cross-ratio invariance over $\mathbb{Z}[i]$ (`mobius_complex_cross_ratio_invariance`), and all-$d$ Apollonius orthogonal sphere pencil (`all_d_apollonius_orthogonal_circle_pencil`).

3. **Ptolemy, Concyclic Determinant, Casey 4-Circle Theorem, & Miquel 4-Circle Theorem (Theorems 12–16):**
   - Complex Ptolemy–Euler identity + norm-Lagrange SOS + concyclic equality biconditional (`complex_ptolemy_euler_sos_and_concyclic_iff`), explicit $4\times 4$ lifting determinant equating $\det[x_k^2+y_k^2, x_k, y_k, 1] = \mathrm{Im}((z_1-z_2)(z_3-z_4)\overline{(z_1-z_4)(z_2-z_3)})$ (`concyclic_four_by_four_det_equals_im_cross_ratio`), Casey $4\times 4$ Heron factorization (`casey_four_by_four_tangent_determinant_heron_factorization`), rational stereographic Casey tangent theorem (`casey_rational_stereographic_tangent_theorem`), and Miquel 4-circle cross-ratio product identity (`miquel_four_circle_cross_ratio_product_identity`).

4. **Pappus Arbelos Chain, Archimedes Twins, Soddy Hexlet, Steiner Porism, & Ford–Farey Circles (Theorems 17–21):**
   - Exact all-$n \in \mathbb{Z}$ Pappus arbelos chain tangencies & height law $y_n = 2n r_n$ (`pappus_arbelos_chain_all_n_tangency_and_height_law`), Archimedes twin circles equal radius & altitudes (`archimedes_twin_circles_equal_radius_and_altitude`), Soddy 1936 hexlet period-6 recurrence & opposite-sum conservation $h_1+h_4=h_2+h_5=h_3+h_6=2(A+B+C)$ (`soddy_hexlet_period_six_and_opposite_sum_conservation`), Steiner porism rational closures for $n=3,4,6$ (`steiner_porism_rational_inversive_closures_n3_n4_n6`), and Ford–Farey tangency + mediant Descartes (`ford_circle_farey_tangency_and_mediant_descartes`).

5. **Poncelet–Fuss Bicentric Closure ($n=3,4,6$), Monge Radical Center, Power-of-a-Point, & Planar Cayley–Menger (Theorems 22–26):**
   - Euler–Chapple ($n=3$) & Fuss ($n=4$) bicentric SOS (`euler_chapple_and_fuss_n4_bicentric_sos`), Fuss ($n=6$) bicentric hexagon normal form & positive-coefficient proof of $4r^2 \le 3R^2$ (`fuss_n6_bicentric_hexagon_exact_bound`), Monge radical axis concurrence & coaxal pencil (`radical_axis_concurrence_and_coaxal_power_pencil`), all-$d$ Stewart–Apollonius midpoint-power identity (`all_d_power_of_point_and_orthogonal_circle_criterion`), and 4-point planar Cayley–Menger determinant vanishing (`ptolemaic_cayley_menger_six_edge_identity`).

## Verification & Reproducibility

```bash
# 1. Lean 4.36.0 build + strict 26/26 distinct source-matched core-axiom audit
cd lean
lake build
lake env lean AuditAxioms.lean

# 2. Maximally hardened zero-float SymPy & pytest verification
cd ..
python scripts/verify_zero_float.py
pytest -v tests/test_inversive_circle_geometry.py

# 3. Isolated 35-digit mpmath Figure 1 coordinates
python scripts/compute_fig1_coords.py
```

## Licensing & Attribution

- **Manuscript (`paper/`):** CC-BY-4.0
- **Lean 4 formalization & Python verification code (`lean/`, `scripts/`, `tests/`):** MIT License
- **AI Assistance Disclosure:** Formal verification engineering, symbolic verification scripts, and manuscript typesetting were prepared with assistance from Google Antigravity, with every theorem machine-checked by the Lean 4.36.0 kernel and independently verified by exact integer/rational SymPy algebra.
