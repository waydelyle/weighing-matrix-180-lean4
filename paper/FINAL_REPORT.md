# Weighing Matrices of Order 180: Complete 181-Weight Closure and Formal Lean 4 Proof

## 1. Main Result

A weighing matrix `W(n, w)` is an `n x n` matrix `W` with entries in `{-1, 0, +1}` satisfying `W * W^T = w * I_n`. This repository provides an explicit `W(180, w)` for **all 181 weights `w in {0, 1, ..., 180}`**, accompanied by an independent exact C++20 corpus verifier and a complete formal proof in Lean 4.36.0 + Mathlib.

- **All six final Table-3 gaps closed.** Perreault's December 2026 Table 3 left 76 weights open at order 180. The prior partial order-180 repository ([waydelyle/weighing-matrices-order-180](https://github.com/waydelyle/weighing-matrices-order-180), DOI `10.5281/zenodo.25766201`) supplied witnesses for 70 of those 76 weights. This work resolves the final six weights: `167, 168, 173, 175, 176, 177`, honestly distinguishing **4 frontier novelty candidates (`167, 168, 173, 176`)** from **2 classical Wallis (1970) / Baumert-Hall Table-3 closures (`175, 177`)**.
- **Dual provably inequivalent witnesses at `w = 167` and `w = 168`.** Two structurally distinct constructions are formally certified in Lean 4 at each of `w = 167` and `w = 168`, and proved Hadamard-inequivalent (even up to transposition) by exact common-zero pair histograms, row-profile counts, zero-graph connectivity, and `GF(2)` ranks.
- **Exact matrix verification.** The standalone C++20 verifier checks all 181 primary matrices and both alternates (`183 / 183` matrices): `11,858,400` exact 64-bit integer dot products covering both `W * W^T = wI` and `W^T * W = wI`, alongside 5 negative mutation controls (`5 / 5` caught).
- **Formal Lean 4.36.0 proof.** `WeighingMatrix.weighing_matrix_conjecture_m45` covers every natural `w <= 4 * 45`, and `WeighingMatrix.weighing_matrix_180_int` covers every integer `0 <= w <= 180`. The 15-module build compiles cleanly under `lake --wfail build` with zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, and 15 / 15 individual module passes under `leanchecker`.

This resolves the case `m = 45` (`n = 4 * 45 = 180`) of the Weighing Matrix Conjecture. The general conjecture for all `m >= 1` remains open.

![All 181 weights by construction and provenance](../figures/closure_180.png)

**Figure 1.** Construction family and historical provenance partition for all 181 weights at order 180. Construction family and provenance are tracked independently (for example, `w = 169` uses Perreault's cyclic `C_45` Goethals-Seidel witness).

## 2. The Six Frontier Weights and Dual Alternates

| `w` | Primary Construction | Zeros / Row | Matrix SHA-256 (first 16) | Status |
|---:|---|---:|---|---|
| 167 | Coupled Goethals-Seidel, `C_3 x C_3 x C_5` | 13 | `b4a6a628c24f0a5a` | Novelty candidate |
| 168 | Coupled Goethals-Seidel, `C_3 x C_3 x C_5` | 12 | `dff8fd4e08453224` | Novelty candidate |
| 173 | Low-symmetry Goethals-Seidel, `C_3 x C_3 x C_5` | 7 | `cd47ca92145835c5` | Novelty candidate |
| 175 | `OD(20; 5, 5, 5, 5)` plug-in on `C_9` | 5 | `3d15c1a919a45256` | Classical Table-3 closure |
| 176 | Low-symmetry Goethals-Seidel, `C_3 x C_3 x C_5` | 4 | `0151e7ed2a537eed` | Novelty candidate |
| 177 | `OD(12; 3, 3, 3, 3)` plug-in on `C_15` | 3 | `8220fbe5b7743480` | Classical Table-3 closure |

| `w` | Alternate Construction | Zeros / Row | Matrix SHA-256 (first 16) |
|---:|---|---:|---|
| 167 | Cyclic Goethals-Seidel, `C_45` (`C_9 x C_5`) | 13 | `de16d6d9f86f1720` |
| 168 | `OD(12; 1, 1, 2, 8)` plug-in on `C_15` | 12 | `2b63f6e1fdef38bf` |

Write `PAF_i(h)` for the periodic autocorrelation of block `i` at lag `h`, `z_i` for its number of zeros, and `s_i` for its multiplicity in the array. A valid witness satisfies `sum_i s_i z_i = 180 - w` and `sum_i s_i PAF_i(h) = 0` at every nontrivial lag `h != 0`.

![Zero budgets and exact PAF cancellation](../figures/frontier_diagnostics.png)

**Figure 2.** Weighted zero budgets `s_i z_i` and exact weighted periodic autocorrelation cancellation `max |sum_i s_i PAF_i(h)| = 0` across all six primary frontier witnesses and both alternates.

### Hadamard Inequivalence of Paired Witnesses at `w = 167` and `w = 168`

Signed row and column permutations preserve the number of common zero positions shared by every pair of rows. Over all `C(180, 2) = 16,110` unordered row pairs, the common-zero histograms separate both pairs sharply:

| Matrix | 0 | 2 | 4 | 6 | 8 | 10 | 12 | Distinct Row Profiles | Additional Invariant |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `W180_167` (`C_3^2 x C_5`) | 9,720 | 5,784 | 582 | 24 | 0 | 0 | 0 | 4 | Zero-graph components `[180]` |
| `W180_167_cyclic` (`C_45`) | 11,790 | 1,980 | 2,070 | 180 | 90 | 0 | 0 | 1 | Zero-graph components `[60, 60, 60]` |
| `W180_168` (`C_3^2 x C_5`) | 11,556 | 3,306 | 1,116 | 126 | 6 | 0 | 0 | 17 | `GF(2)` rank `88` |
| `W180_168_od12` (`OD12 x C_15`) | 13,500 | 720 | 1,080 | 360 | 360 | 0 | 90 | 2 | `GF(2)` rank `64` |

In every one of the four matrices, the column common-zero histogram is identical to the row common-zero histogram, establishing inequivalence even when transposition is permitted. Lean 4 certifies the existence of all four matrices; inequivalence is verified by exact integer computation in `verification/verify_corpus.cpp` and `scripts/decode_check.py`.

## 3. Novelty Accounting and Classical Reclassification

We present a complete order-180 table with **four new frontier candidate weights (`167, 168, 173, 176`)** and do not claim worldwide historical priority.

- **Frontier novelty candidates (`167, 168, 173, 176`):** None appears in the published tables, public repositories, or arXiv records checked as of December 2026. Note that `w = 168` also admits an orthogonal-design plug-in into `OD(12; 1, 1, 2, 8)` with searched `C_15` blocks alongside the coupled `C_3^2 x C_5` witness.
- **Classical Table-3 closures (`175, 177`):** These close two open slots in Perreault's Table 3 but follow directly from classical ingredients. Given a Baumert-Hall design `OD(4t; t, t, t, t)` and Wallis (1970) good matrices `(I + S, B, C, D)` of odd order `m` (with `S` skew and zero-diagonal), replacing `I + S` with `S` produces **`W(4tm, t(4m - 1))`**. Setting `(t, m) = (5, 9)` and `(3, 15)` gives `W(180, 175)` and `W(180, 177)`.
- **Retroactive reclassification of `w = 165` and `w = 171`:** The same `W(4tm, t(4m - 1))` construction with `(t, m) = (15, 3)` and `(9, 5)` yields `W(180, 165)` and `W(180, 171)`. Together with the earlier elementary reclassification of `w = 92`, this adjusts the prior order-180 repository's 42-weight candidate class to 40 remaining candidates (8 of which remain conditional on zero-diagonal `W(90, k)` doubling).

| Provenance Class | Weights |
|---|---:|
| Perreault Table 3, classical | 97 |
| Perreault Table 3, Goethals-Seidel | 8 |
| Prior `nakanoh` certificates | 19 |
| Prior order-180 candidate class (including `165` and `171`) | 42 |
| Prior order-180 elementary (5) and reclassified (`w = 92`) | 6 |
| Prior order-180 held for possible order-90 `2k` doubling | 3 |
| New frontier novelty candidates (`167, 168, 173, 176`) | 4 |
| Classical Wallis / Baumert-Hall Table-3 closures (`175, 177`) | 2 |
| **Total** | **181** |

## 4. Mathematical Constructions and Exclusions

### Mod 4 Zero-Parity Lemma and Symmetric-Block Obstruction

Let `Z_i` be the zero set of block `i`, let `z = sum_i |Z_i|` be the total zero count across four blocks of length 45, and let `E(h) = sum_i PAF_{1_{Z_i}}(h)` count zero-zero pairs at lag `h`. Cancellation of `sum_i PAF_i(h) = 0` at `h != 0` forces `E(h)` to be even and

```text
(-1)^(z + E(h)/2) = prod { x_i(j) : exactly one of j + h, j - h lies in Z_i }
```

For four fully symmetric blocks and odd `z`, summing over all nonzero lags yields `sum_i z_i (z_i - 1) >= 88`, which immediately rules out fully symmetric four-block Goethals-Seidel witnesses at `w in {173, 175, 177}`. At `w = 167` (`z = 13`), parity further forces at least one zero in each odd-weight symmetric block to occupy the identity element, capping each block at at most 7 zeros and bounding `sum_i z_i (z_i - 1) <= 72 < 88`, ruling out fully symmetric blocks at `w = 167` as well. These obstructions motivate breaking full inversion symmetry.

### Low-Symmetry Template on `U x C_5`

Take `U = C_9` (yielding `C_45`) or `U = C_3 x C_3` (yielding `C_3^2 x C_5`), and impose `x(u, -v) = x(u, v)` with `x(-u, v) = +/- x(u, v)` for `u != 0`. This reduces the search space to 14 lag classes while retaining sufficient sign freedom to bypass the symmetric-block obstruction. This template produced the alternate cyclic witness `W(180, 167)` on `C_45` and the primary witnesses `W(180, 173)` and `W(180, 176)` on `C_3^2 x C_5`.

### Coupled Order-4 Multiplier Construction

Let `f` be an order-4 automorphism of `C_3^2 x C_5`. Two blocks are taken as signed eigenfunctions of `f`, the third block is a signed eigenfunction of `f^2`, and the fourth block is defined as the third composed with `f`. Although the third and fourth blocks need not have `f`-invariant autocorrelations individually, their autocorrelation sum is `f`-invariant. This coupled construction produced primary `W(180, 167)` and primary `W(180, 168)`.

### Amicable Weighted Orthogonal Design Plug-In

If `A` is any circulant matrix of order `m` and `S_1, S_2, S_3` are symmetric circulants of order `m`, then `A, S_1 R, S_2 R, S_3 R` (where `R` is the reversal matrix) are pairwise amicable. Substituting them into an orthogonal design `OD(n; s_1, s_2, s_3, s_4)` with `mn = 180` whose weighted Gram sum equals `w * I_m` yields `W(180, w)`. The formalized theorem `WM.OD.design` handles arbitrary multiplicity tuples `(s_1, s_2, s_3, s_4)`, covering uniform `(5, 5, 5, 5)` at `w = 175`, uniform `(3, 3, 3, 3)` at `w = 177`, and non-uniform `(1, 1, 2, 8)` at alternate `w = 168`.

### Algebraic Exclusions for All Six Frontier Weights

| Classical Route | Exclusion Proof for `w in {167, 168, 173, 175, 176, 177}` |
|---|---|
| Direct sum | Any proper summand has order at most `90 < 167` |
| Nontrivial Kronecker product | Every proper factorization of `180` yields maximum weight `<= 153 < 167` |
| Order-90 doubling (`2k` or `2k + 2`) | Requires `W(90, k)` for `k in {84, 83, 88, 87}`, none of which is a sum of two squares |
| Skew doubling (`2k + 1`) | Requires `k in {83, 86, 87, 88}`, none of which is a perfect square |

## 5. Formal Verification Architecture

- **Lean 4.36.0 + Mathlib (15 modules, 8 generated):** The proof is organized into 6 handwritten algebraic core modules (`Basic`, `Cert`, `GS`, `OD`, `Paley`, `Range`), 8 deterministically generated certificate and coverage modules (`D175`, `D177`, `Weights0`..`Weights3`, `Alternates`, `Cover`), and the top-level interface `Solution.lean`.
- **Small algebraic certificates:** The Lean kernel verifies exact periodic autocorrelations, orthogonal-design signed counts, and amicability identities directly via `decide +kernel`, avoiding explicit `180 x 180` matrix multiplication inside the kernel.
- **Strict cleanliness:** Zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom` declarations, zero `set_option` overrides, zero warnings under `lake --wfail build`. Every audited theorem uses strictly `[propext, Classical.choice, Quot.sound]`.
- **Independent cross-checks:**
  1. `scripts/generate.py --check` verifies byte-for-byte reproducibility of all 8 generated `.lean` modules from `certificates_180.json`.
  2. `scripts/decode_check.py` parses the bitmasks and OD tables directly back out of the `.lean` source files, expands all 183 full `180 x 180` matrices, confirms every SHA-256 digest matches `matrices/`, verifies both Gram identities, and checks the common-zero inequivalence invariants at `167` and `168`.
  3. `verification/verify_corpus.cpp` independently loads all 183 `.mat` files from disk, verifies `11,858,400` exact 64-bit integer dot products, catches `5 / 5` negative mutation controls, and computes `GF(2)/GF(3)/GF(5)/GF(7)` ranks and zero-overlap invariants.
  4. `lake env leanchecker -v` replays every one of the 15 compiled `.olean` modules through the standalone Lean kernel checker.
  5. `scripts/comparator.py` (for Linux environments with Bubblewrap) stages the independent `audit_template/Challenge.lean` and invokes `lake comparator` to verify exact theorem statement equivalence and permitted axioms inside a sandbox.

![Dual-witness inequivalence and verification architecture](../figures/inequivalence_and_verification.png)

**Figure 3.** Left: exact unordered-pair common-zero histograms proving Hadamard inequivalence (even up to transposition) at `w = 167` and `w = 168`. Right: end-to-end formal verification architecture connecting the 15-module Lean 4.36.0 proof, standalone kernel replay, certificate decoder, and C++20 corpus verifier.

## 6. Reproducing the Figures

All three figures in `figures/` are regenerated directly from `certificates_180.json` and `matrices/` (with zero external dependencies beyond Python, NumPy, Matplotlib, and Pillow):

```sh
python3 figures/make_figures.py
```

The script recomputes all 179 autocorrelation cancellation checks, all 8 frontier Gram matrices, and all inequivalence invariants before rendering and optimizing the PNG outputs.
