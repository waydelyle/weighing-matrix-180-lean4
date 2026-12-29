module

public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace WeighingMatrix

/-- Definition from Formal Conjectures, Wikipedia/WeighingMatrix.lean. -/
def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

/-- The complete m = 45 instance, with the fixed positive parameter substituted. -/
theorem weighing_matrix_conjecture_m45 (w : ℕ) (hw : w ≤ 4 * 45) :
    ∃ W, IsWeighingMatrix (n := 4 * 45) w W := by
  sorry

/-- The same range with integer weight and the matrix equation displayed. -/
theorem weighing_matrix_180_int (w : ℤ) (h0 : 0 ≤ w) (h1 : w ≤ 180) :
    ∃ W : Matrix (Fin 180) (Fin 180) ℤ,
      (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧ W * W.transpose = w • 1 := by
  sorry

end WeighingMatrix
