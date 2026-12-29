module

public import WM.Basic

@[expose] public section

namespace WM

variable {G : Type} [AddCommGroup G] [Fintype G]

def paf (f : G → ℤ) (h : G) : ℤ := ∑ z, f z * f (z+h)

namespace GS
def L (f : G → ℤ) (x z : G) := f (z-x)
def R (f : G → ℤ) (x z : G) := f (-x-z)
def S (f : G → ℤ) (x z : G) := f (x+z)

variable (f g : G → ℤ) (x y : G)

theorem LL : dot (L f x) (L f y) = paf f (x-y) := by
  apply Fintype.sum_equiv (Equiv.subRight x)
  intro z
  change f (z-x) * f (z-y) = f (z-x) * f (z-x+(x-y))
  rw [show z-x+(x-y) = z-y by abel]

theorem SS : dot (S f x) (S f y) = paf f (x-y) := by
  apply Fintype.sum_equiv (Equiv.addLeft y)
  intro z
  change f (x+z) * f (y+z) = f (y+z) * f (y+z+(x-y))
  rw [show y+z+(x-y) = x+z by abel, mul_comm]

theorem RR : dot (R f x) (R g y) = dot (S g x) (S f y) := by
  apply Fintype.sum_equiv (Equiv.subLeft (-x-y))
  intro z
  change f (-x-z) * g (-y-z) = g (x+(-x-y-z)) * f (y+(-x-y-z))
  rw [show x+(-x-y-z) = -y-z by abel, show y+(-x-y-z) = -x-z by abel, mul_comm]

theorem LR : dot (L f x) (R g y) = dot (R g x) (L f y) := by
  apply Fintype.sum_equiv (Equiv.addLeft (y-x))
  intro z
  change f (z-x) * g (-y-z) = g (-x-(y-x+z)) * f (y-x+z-y)
  rw [show -x-(y-x+z) = -y-z by abel, show y-x+z-y = z-x by abel, mul_comm]

theorem LS : dot (L f x) (S g y) = dot (S g x) (L f y) := by
  apply Fintype.sum_equiv (Equiv.addLeft (y-x))
  intro z
  change f (z-x) * g (y+z) = g (x+(y-x+z)) * f (y-x+z-y)
  rw [show x+(y-x+z) = y+z by abel, show y-x+z-y = z-x by abel, mul_comm]

theorem RS : dot (R f x) (S g y) = dot (R g x) (S f y) := by
  apply Fintype.sum_equiv (Equiv.subLeft (-x-y))
  intro z
  change f (-x-z) * g (y+z) = g (-x-(-x-y-z)) * f (y+(-x-y-z))
  rw [show -x-(-x-y-z) = y+z by abel, show y+(-x-y-z) = -x-z by abel, mul_comm]

omit [AddCommGroup G] in
theorem dn : dot (-f) g = -dot f g := by simp [dot, Finset.sum_neg_distrib]
omit [AddCommGroup G] in
theorem nd : dot f (-g) = -dot f g := by simp [dot, Finset.sum_neg_distrib]
omit [AddCommGroup G] in
theorem dc : dot f g = dot g f := by simp [dot, mul_comm]

def blocks (a b c d : G → ℤ) : Fin 4 → Fin 4 → G → G → ℤ :=
  ![![L a, R b, R c, R d], ![-R b, L a, -S d, S c],
    ![-R c, S d, L a, -S b], ![-R d, -S c, S b, L a]]

theorem goethals_seidel [DecidableEq G] {w : ℕ} (a b c d : G → ℤ)
    (sa : ∀ z, Sign3 (a z)) (sb : ∀ z, Sign3 (b z))
    (sc : ∀ z, Sign3 (c z)) (sd : ∀ z, Sign3 (d z))
    (hp : ∀ h, paf a h + paf b h + paf c h + paf d h =
      if h = 0 then (w : ℤ) else 0) : Has (4 * Fintype.card G) w := by
  apply flatten (by simp) (blocks a b c d)
  · intro i j u v
    fin_cases i <;> fin_cases j <;> simp [blocks,L,R,S] <;>
      first | apply sa | apply sb | apply sc | apply sd |
        apply Sign3.neg; first | apply sb | apply sc | apply sd
  intro i j u v
  wlog hij : i ≤ j generalizing i j u v
  · rw [show (∑ k, dot (blocks a b c d i k u) (blocks a b c d j k v)) =
        ∑ k, dot (blocks a b c d j k v) (blocks a b c d i k u) from
          Finset.sum_congr rfl (fun _ _ => dc _ _), this j i v u (le_of_not_ge hij)]
    simp [eq_comm]
  have h := hp (u-v)
  simp only [sub_eq_zero] at h
  fin_cases i <;> fin_cases j <;> first | exact False.elim (by revert hij; decide) |
    (simp [Fin.sum_univ_four, blocks, dn, nd, LL, LR, LS, RR, SS,
      RS b c, RS b d, RS c d, ← h, add_comm, add_left_comm, add_assoc])
end GS

end WM
