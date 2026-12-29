# Sources, Attribution, and License Notice

## Repository License and Adapted Definition

Original code, certificates, matrix witnesses, scripts, and documentation in this repository are released under the MIT License (see `LICENSE`).

The public predicate `WeighingMatrix.IsWeighingMatrix` in `WM/Basic.lean` and the independent challenge specification in `audit_template/Challenge.lean` adapt the definition from [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/WeighingMatrix.lean), which is licensed under the Apache License, Version 2.0. The public theorems in `Solution.lean` specialize the order to `n = 4 * 45 = 180` and add an equivalent integer-weight formulation.

## Mathematical Construction Provenance

The complete 181-weight closure at order 180 combines explicit witnesses across the following construction families:

1. **Frontier novelty candidates (`w in {167, 168, 173, 176}`):**
   - Primary `W(180, 167)` and `W(180, 168)`: coupled Goethals-Seidel arrays over the product group `C_3^2 x C_5` using an order-4 group automorphism coupling two block pairs.
   - Primary `W(180, 173)` and `W(180, 176)`: Goethals-Seidel arrays over `C_3^2 x C_5` using low-symmetry block templates over `(C_3 x C_3) x C_5`.
   - Alternate `W(180, 167)` (`W180_167_cyclic.mat`, `WeighingMatrix.w167_cyclic`): cyclic Goethals-Seidel array over `C_45` (isomorphic to `C_9 x C_5`), provably inequivalent to primary `W(180, 167)` even up to transposition.
   - Alternate `W(180, 168)` (`W180_168_od12.mat`, `WeighingMatrix.w168_od12`): weighted orthogonal design plug-in `OD(12; 1, 1, 2, 8)` with circulant/back-circulant amicable blocks over `C_15`, provably inequivalent to primary `W(180, 168)` even up to transposition.
   - None of `{167, 168, 173, 176}` appeared in the published tables, repositories, or arXiv preprints surveyed as of December 2026; worldwide historical priority is not claimed.

2. **Classical Wallis (1970) / Baumert-Hall Table-3 gap closures (`w in {175, 177}`):**
   - `W(180, 175)`: `OD(20; 5, 5, 5, 5)` Baumert-Hall array plugged with amicable circulant/back-circulant blocks over `C_9` (good matrices of odd order `m = 9` with the diagonal removed from the skew block).
   - `W(180, 177)`: `OD(12; 3, 3, 3, 3)` Baumert-Hall array plugged with amicable circulant/back-circulant blocks over `C_15` (good matrices of odd order `m = 15` with the diagonal removed from the skew block).
   - In general, substituting the zero-diagonal skew block `S` in place of `I + S` for good matrices `(I + S, B, C, D)` of odd order `m` inside a Baumert-Hall design `OD(4t; t, t, t, t)` yields `W(4tm, t(4m - 1))`. The four specializations `(t, m) = (15, 3), (9, 5), (5, 9), (3, 15)` account for weights `165, 171, 175, 177` at order 180.

3. **Prior partial order-180 archive and classical literature:**
   - The prior repository [waydelyle/weighing-matrices-order-180](https://github.com/waydelyle/weighing-matrices-order-180) (Zenodo DOI `10.5281/zenodo.25766201`) supplied 70 primary `C_3^2 x C_5` Goethals-Seidel witnesses, including the 42-weight candidate class (of which `w = 165` and `w = 171` are retroactively reclassified as consequences of the classical Wallis/Baumert-Hall `W(4tm, t(4m - 1))` construction above), 6 elementary/reclassified weights (including `w = 92`), and 3 held order-90 doubling weights (`148, 160, 164`).
   - [Perreault's weighing-matrix inventory (`mik-tf/weighing-matrices-160`)](https://github.com/mik-tf/weighing-matrices-160/blob/bf611c29a57fb34a79fbf40717e1a2ff5754daf3/data/gs-witnesses-frontier-164-196.txt) supplies the cyclic `C_45` Goethals-Seidel record for `w = 169` and the Table 3 benchmark context for order 180 (97 classical weights + 8 Goethals-Seidel weights).
   - [Nakanoh's order-196 repository (`nakanoh/weighing-matrix-196`)](https://github.com/nakanoh/weighing-matrix-196/tree/2dc21fa5594733cb9567514b307171510196a387) provides prior certificates for 19 order-180 weights, and [Nakanoh's order-200 Lean 4 project (`nakanoh/weighing-matrix-200`)](https://github.com/nakanoh/weighing-matrix-200/tree/e67fecd16c13613e62ac5ff55c922ad751d3c6ba) informed the formal statement, regeneration, and independent audit layout.
   - Classical mathematical foundations: R. E. A. C. Paley (1933) quadratic-character conference and Hadamard matrices (`w = 178, 179, 180`), L. D. Baumert and M. Hall Jr. (1965) orthogonal designs, J. M. Goethals and J. J. Seidel (1970) skew-Hadamard array, J. Wallis (Seberry) (1970) thesis on good matrices of odd orders up to 15 (as documented by C. Bright et al., [arXiv:1811.05094](https://arxiv.org/abs/1811.05094)), and A. V. Geramita and J. Seberry (1979), *Orthogonal Designs: Quadratic Forms and Hadamard Matrices*.
   - The Lean 4 formalization depends on [Mathlib4](https://github.com/leanprover-community/mathlib4) at the exact commit recorded in `lake-manifest.json`.
