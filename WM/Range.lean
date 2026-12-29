module

public import WM.Paley

@[expose] public section

namespace WM

theorem w0 : Has 180 0 := zero_matrix 180

theorem two : Has 2 2 := by
  apply realize (I := Fin 2) (by simp) (fun i j => if i = 1 ∧ j = 1 then -1 else 1)
  · intro i j
    split <;> simp [Sign3]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dot, Fin.sum_univ_two]

theorem q89 : Has 90 89 := by
  let _ : Fact (Nat.Prime 89) := ⟨by decide +kernel⟩
  simpa only [ZMod.card] using Paley.conference (F := ZMod 89)
    (by rw [ZMod.ringChar_zmod_n]; decide)

theorem w178 : Has 180 178 := kronecker two q89

theorem w179 : Has 180 179 := by
  let _ : Fact (Nat.Prime 179) := ⟨by decide +kernel⟩
  simpa only [ZMod.card] using Paley.conference (F := ZMod 179)
    (by rw [ZMod.ringChar_zmod_n]; decide)

theorem w180 : Has 180 180 := by
  let _ : Fact (Nat.Prime 179) := ⟨by decide +kernel⟩
  simpa only [ZMod.card] using Paley.hadamard (F := ZMod 179)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by rw [ZMod.card])


def Covered (n : ℕ) := ∀ w, w < n → Has 180 w

theorem extend {n : ℕ} (prior : Covered n) (new : Has 180 n) : Covered (n+1) := by
  intro w hw
  rcases Nat.lt_succ_iff_lt_or_eq.mp hw with he|he
  · exact prior w he
  · exact he.symm ▸ new

end WM
