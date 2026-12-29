module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

namespace WeighingMatrix

open Matrix

def IsWeighingMatrix {n : Nat} (w : Nat) (W : Matrix (Fin n) (Fin n) Int) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : Int) • 1

end WeighingMatrix

namespace WM

open WeighingMatrix

def Has (n w : ℕ) := ∃ W : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix w W

def Sign3 (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

theorem Sign3.neg {x : ℤ} (h : Sign3 x) : Sign3 (-x) := by
  rcases h with h|h|h <;> simp [Sign3, h]

theorem Sign3.mul {x y : ℤ} (h : Sign3 x) (k : Sign3 y) : Sign3 (x*y) := by
  rcases h with h|h|h <;> rcases k with k|k|k <;> simp [Sign3, h, k]

def dot {I : Type} [Fintype I] (f g : I → ℤ) : ℤ := ∑ i, f i * g i

theorem realize {I : Type} [Fintype I] [DecidableEq I] {n w : ℕ}
    (card : Fintype.card I = n) (A : I → I → ℤ)
    (sg : ∀ i j, Sign3 (A i j))
    (gram : ∀ i j, dot (A i) (A j) = if i = j then (w : ℤ) else 0) :
    Has n w := by
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨Matrix.of fun i j => A (e i) (e j), fun i j => sg _ _, ?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change (∑ k, A (e i) (e k) * A (e j) (e k)) = _
  rw [e.sum_comp (fun k => A (e i) k * A (e j) k)]
  simpa [dot, e.injective.eq_iff] using gram (e i) (e j)

theorem flatten {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n w : ℕ} (card : Fintype.card I * Fintype.card J = n)
    (A : I → I → J → J → ℤ) (sg : ∀ i j x y, Sign3 (A i j x y))
    (gram : ∀ i j x y, (∑ k, dot (A i k x) (A j k y)) =
      if i = j ∧ x = y then (w : ℤ) else 0) : Has n w := by
  apply realize ((Fintype.card_prod (α := I) (β := J)).trans card)
    (fun i j => A i.1 j.1 i.2 j.2) (fun i j => sg _ _ _ _)
  rintro ⟨i,x⟩ ⟨j,y⟩
  rw [dot, Fintype.sum_prod_type]
  simpa [dot] using gram i j x y

theorem zero_matrix (n : ℕ) : Has n 0 :=
  ⟨0, by simp, by simp⟩

theorem rows {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (h : IsWeighingMatrix w A)
    (i j : Fin n) : dot (A i) (A j) = if i = j then (w : ℤ) else 0 := by
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) h.2
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hh
  simpa [dot] using hh

theorem kronecker {a b u v : ℕ} (h : Has a u) (k : Has b v) : Has (a*b) (u*v) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := k
  apply flatten (I := Fin a) (J := Fin b) (by simp)
    (fun i j x y => A i j * B x y) (fun i j x y => Sign3.mul (ha.1 i j) (hb.1 x y))
  intro i j x y
  have e : (∑ t, dot (fun z => A i t * B x z) (fun z => A j t * B y z)) =
      dot (A i) (A j) * dot (B x) (B y) := by
    unfold dot
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [e, rows ha, rows hb]
  split_ifs <;> simp_all

end WM
