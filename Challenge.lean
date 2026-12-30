module

public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# Order-180 Weighing Matrix Conjecture (m = 45)

A weighing matrix `W(n, w)` of order `n` and weight `w` is an `n x n` matrix
with entries in `{-1, 0, 1}` satisfying `W * W^T = w * I_n`.

The Weighing Matrix Conjecture (Wallis 1972; Geramita and Seberry 1979)
asserts that for every `m >= 1` and every `0 <= w <= 4 * m`, there exists a
weighing matrix `W(4 * m, w)`. This Challenge states the complete finite
instance `m = 45` (`n = 180`), covering all 181 weights `w` in
`{0, 1, ..., 180}` in both natural-number and integer-weight forms. The
general conjecture for arbitrary `m >= 1` remains open.

The predicate `WeighingMatrix.IsWeighingMatrix` matches
`FormalConjectures/Wikipedia/WeighingMatrix.lean` (Google DeepMind Formal
Conjectures, Apache-2.0) definitionally.
-/

namespace WeighingMatrix

/-- `W` is a weighing matrix `W(n, w)` of order `n` and weight `w` if every
entry lies in `{-1, 0, 1}` and `W * W^T = w * I_n` over `ℤ`.
Matches `FormalConjectures/Wikipedia/WeighingMatrix.lean` definitionally. -/
def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

/-- Complete resolution of the `m = 45` (`n = 4 * 45 = 180`) instance of the
Weighing Matrix Conjecture: for every natural weight `w <= 180`, there exists
a weighing matrix `W(180, w)`. -/
theorem weighing_matrix_conjecture_m45 (w : ℕ) (hw : w ≤ 4 * 45) :
    ∃ W, IsWeighingMatrix (n := 4 * 45) w W := by
  sorry

/-- Equivalent integer-weight formulation for order `180`: for every integer
`0 <= w <= 180`, there exists a `180 x 180` matrix `W` with entries in
`{-1, 0, 1}` satisfying `W * W^T = w * I_180`. -/
theorem weighing_matrix_180_int (w : ℤ) (h0 : 0 ≤ w) (h1 : w ≤ 180) :
    ∃ W : Matrix (Fin 180) (Fin 180) ℤ,
      (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧ W * W.transpose = w • 1 := by
  sorry

end WeighingMatrix
