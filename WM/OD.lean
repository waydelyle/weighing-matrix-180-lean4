module

public import WM.Cert

@[expose] public section

namespace WM

namespace OD

def idx (u : ℕ) : Fin 4 := ⟨u%4, Nat.mod_lt _ (by decide)⟩
def sgn (u : ℕ) : ℤ := if u < 4 then 1 else -1

def part (u v : ℕ) (a b : Fin 4) : ℤ :=
  if a = idx u ∧ b = idx v then sgn u * sgn v else 0

def count (M : ℕ → ℕ → ℕ) (n i j : ℕ) (a b : Fin 4) : ℤ :=
  Cert.fold (fun k => part (M i k) (M j k) a b) n

theorem evaluate (M : ℕ → ℕ → ℕ) (n i j : ℕ) (D : Fin 4 → Fin 4 → ℤ) :
    (∑ k : Fin n, sgn (M i k.val) * sgn (M j k.val) *
      D (idx (M i k.val)) (idx (M j k.val))) =
    ∑ a, ∑ b, count M n i j a b * D a b := by
  simp only [count, ← Cert.fold_sum, Finset.sum_mul]
  conv_rhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [part, ite_mul, ite_and]

def rows (m : ℕ) (A : Fin 4 → ℕ → ℕ → ℤ) (a b : Fin 4) (x y : ℕ) : ℤ :=
  Cert.fold (fun t => A a x t * A b y t) m

theorem design {m n w : ℕ} (r : Fin 4 → ℕ) (card : n*m=180) (M : ℕ → ℕ → ℕ)
    (A : Fin 4 → ℕ → ℕ → ℤ)
    (signs : ∀ a (x y : Fin m), Sign3 (A a x.val y.val))
    (od : ∀ i j : Fin n, ∀ a b, count M n i.val j.val a b + count M n i.val j.val b a =
      if i = j ∧ a = b then 2*(r a : ℤ) else 0)
    (amicable : ∀ a b (x y : Fin m), rows m A a b x.val y.val = rows m A b a x.val y.val)
    (diag : ∀ x y : Fin m, Cert.fold (fun a => (r (idx a) : ℤ) * rows m A (idx a) (idx a) x.val y.val) 4 =
      if x = y then (w : ℤ) else 0) : Has 180 w := by
  apply flatten (I := Fin n) (J := Fin m) (by simpa using card)
    (fun i j x y => sgn (M i.val j.val) * A (idx (M i.val j.val)) x.val y.val)
  · intro i j x y
    apply Sign3.mul _ (signs _ x y)
    unfold sgn
    split <;> simp [Sign3]
  intro i j x y
  let D := fun a b => rows m A a b x.val y.val
  have e (u v : ℕ) :
      dot (fun z : Fin m => sgn u * A (idx u) x.val z.val)
          (fun z : Fin m => sgn v * A (idx v) y.val z.val) =
        sgn u * sgn v * D (idx u) (idx v) := by
    simp only [dot,D,rows,← Cert.fold_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [e]
  rw [evaluate]
  let C := count M n i.val j.val
  have flip : (∑ a, ∑ b, C b a * D a b) = ∑ a, ∑ b, C a b * D a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show D b a = D a b from amicable b a x y]
  have double : (∑ a, ∑ b, C a b * D a b) + (∑ a, ∑ b, C a b * D a b) =
      ∑ a, ∑ b, (if i = j ∧ a = b then 2*(r a : ℤ) else 0) * D a b := by
    conv_lhs => rhs; rw [← flip]
    simp only [← Finset.sum_add_distrib, ← add_mul, C, od]
  have d := diag x y
  rw [← Cert.fold_sum] at d
  change (∑ a, (r a : ℤ) * D a a) = _ at d
  by_cases h : i = j
  · subst i
    simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum, d] at double
    simp only [true_and]
    change (∑ a, ∑ b, C a b * D a b) = _
    omega
  · simp [h] at double
    simp only [h, false_and, ite_false]
    change (∑ a, ∑ b, C a b * D a b) = _
    omega
end OD

end WM
