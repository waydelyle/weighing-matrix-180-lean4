module

public import WM.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

namespace WM

namespace Paley
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

-- Shift the two character arguments by x and divide by the first away from zero.
theorem corr (hc : ringChar F ≠ 2) (x y : F) :
    (∑ z, quadraticChar F (z-x) * quadraticChar F (z-y)) =
      (if x = y then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases h : x = y
  · subst y
    have e : ∀ z : F, quadraticChar F (z-x) * quadraticChar F (z-x) =
        1 - if z = x then 1 else 0 := by
      intro z
      by_cases hz : z = x
      · simp [hz]
      · rw [← pow_two, quadraticChar_sq_one (sub_ne_zero.mpr hz), ite_eq_right hz, sub_zero]
    simp only [e, Finset.sum_sub_distrib]; simp
  · let e := ((Equiv.subRight x).trans (Equiv.inv F)).trans
      ((Equiv.mulLeft₀ (x-y) (sub_ne_zero.mpr h)).trans (Equiv.addLeft 1))
    have id : ∀ z, quadraticChar F (z-x) * quadraticChar F (z-y) =
        quadraticChar F (e z) - if z = x then 1 else 0 := by
      intro z
      change _ = quadraticChar F (1+(x-y)*(z-x)⁻¹) - _
      by_cases hz : z = x
      · simp [hz]
      · rw [ite_eq_right hz, sub_zero]
        have t : z-y = (z-x)*(1+(x-y)*(z-x)⁻¹) := by
          rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hz)]
          ring
        rw [t, map_mul, ← mul_assoc, ← pow_two,
          quadraticChar_sq_one (sub_ne_zero.mpr hz), one_mul]
    simp only [id, Finset.sum_sub_distrib, e.sum_comp (quadraticChar F),
      quadraticChar_sum_zero hc]
    simp [h]

def C : Option F → Option F → ℤ
| none, none => 0
| none, some _ => 1
| some _, none => -1
| some x, some y => quadraticChar F (y-x)

theorem good (i j : Option F) : Sign3 (C i j) := by
  cases i <;> cases j <;> simp [C,Sign3,-quadraticChar_apply]
  rename_i x y
  by_cases h : y-x = 0
  · simp [h]
  rcases quadraticChar_dichotomy h with h|h <;> simp [h]

theorem gram (hc : ringChar F ≠ 2) (i j : Option F) :
    dot (C i) (C j) = if i = j then (Fintype.card F : ℤ) else 0 := by
  have s (x : F) : (∑ z, quadraticChar F (z-x)) = 0 :=
    ((Equiv.subRight x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hc)
  rw [dot, Fintype.sum_option]
  cases i <;> cases j <;> simp [C, s, corr hc, -quadraticChar_apply]

theorem conference (hc : ringChar F ≠ 2) :
    Has (Fintype.card F+1) (Fintype.card F) :=
  realize (by simp) (C (F := F)) good (gram hc)

theorem skew (hm : Fintype.card F % 4 = 3) (i j : Option F) :
    C i j = -C j i := by
  cases i <;> cases j <;> simp [C,-quadraticChar_apply]
  rename_i x y
  have h : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (by simp [FiniteField.isSquare_neg_one_iff, hm])
  rw [show y-x = (-1)*(x-y) by ring, map_mul, h, neg_one_mul]

theorem hadamard (hc : ringChar F ≠ 2) (hm : Fintype.card F % 4 = 3) :
    Has (Fintype.card F+1) (Fintype.card F+1) := by
  apply realize (I := Option F) (by simp) (fun i j => C i j + if j = i then 1 else 0)
  · intro i j
    by_cases h : j = i
    · subst j
      have e := skew hm i i
      have : C i i = 0 := by omega
      simp [this, Sign3]
    · simpa [h] using good i j
  intro i j
  have g := gram hc i j
  unfold dot at *
  simp only [add_mul, mul_add, Finset.sum_add_distrib, g, ite_mul, mul_ite,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [skew hm i j]
  by_cases he : i = j
  · simp [he]
  · simp [he, Ne.symm he]

end Paley

end WM
