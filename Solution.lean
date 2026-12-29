module

public import WM.Cover
public import WM.Alternates

@[expose] public section

namespace WeighingMatrix

theorem weighing_matrix_conjecture_m45 (w : ℕ) (hw : w ≤ 4 * 45) :
    ∃ W, IsWeighingMatrix (n := 4 * 45) w W :=
  WM.closed w hw

theorem weighing_matrix_180_int (w : ℤ) (h0 : 0 ≤ w) (h1 : w ≤ 180) :
    ∃ W : Matrix (Fin 180) (Fin 180) ℤ,
      (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧ W * W.transpose = w • 1 := by
  obtain ⟨W, hW, hG⟩ := WM.closed w.toNat (by omega)
  rw [Int.toNat_of_nonneg h0] at hG
  exact ⟨W, hW, hG⟩

end WeighingMatrix
