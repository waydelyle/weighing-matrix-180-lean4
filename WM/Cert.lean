module

public import WM.GS

@[expose] public section

namespace WM

namespace Cert

def fold (f : ℕ → ℤ) : ℕ → ℤ
| 0 => 0
| n+1 => fold f n + f n

theorem fold_sum (f : ℕ → ℤ) (n : ℕ) : (∑ i : Fin n, f i.val) = fold f n := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc, Fin.val_last, fold] using
      congrArg (fun v => v + f n) ih

abbrev G := Fin 3 × Fin 3 × Fin 5
def val (p m i : ℕ) : ℤ :=
  if p.testBit i then 1 else if m.testBit i then -1 else 0
def atG (p m : ℕ) (x : G) : ℤ := val p m (15*x.1.val+5*x.2.1.val+x.2.2.val)

theorem good (p m : ℕ) (x : G) : Sign3 (atG p m x) := by
  unfold atG val
  split_ifs <;> simp [Sign3]

def calcPAF (p m : ℕ) (x y z : ℕ) : ℤ :=
  fold (fun i => fold (fun j => fold (fun k =>
    val p m (15*i+5*j+k) * val p m (15*((i+x)%3)+5*((j+y)%3)+(k+z)%5)) 5) 3) 3

theorem evalPAF (p m : ℕ) (h : G) :
    paf (atG p m) h = calcPAF p m h.1.val h.2.1.val h.2.2.val := by
  unfold paf calcPAF
  simp only [Fintype.sum_prod_type, ← fold_sum]
  rfl

def test (a b c d e f g h w : ℕ) (i j : Fin 3) (k : Fin 5) : Prop :=
  calcPAF a b i.val j.val k.val + calcPAF c d i.val j.val k.val +
  calcPAF e f i.val j.val k.val + calcPAF g h i.val j.val k.val =
    if (i,j,k) = (0 : G) then (w : ℤ) else 0

instance (a b c d e f g h w : ℕ) (i j : Fin 3) (k : Fin 5) :
    Decidable (test a b c d e f g h w i j k) := by unfold test; infer_instance

theorem certify (a b c d e f g h w : ℕ)
    (ok : ∀ i j k, test a b c d e f g h w i j k) : Has 180 w := by
  have res := GS.goethals_seidel (w := w) _ _ _ _
    (good a b) (good c d) (good e f) (good g h) (by
      rintro ⟨i,j,k⟩
      simp only [evalPAF]
      exact ok i j k)
  simpa [G] using res
end Cert

namespace Cert

def cyclicPAF (p m t : ℕ) : ℤ :=
  fold (fun i => val p m i * val p m ((i+t)%45)) 45

def cyclic (p m : ℕ) (x : Fin 45) := val p m x.val

theorem cyclicGood (p m : ℕ) (x : Fin 45) : Sign3 (cyclic p m x) := by
  unfold cyclic val
  split_ifs <;> simp [Sign3]

theorem cyclicEval (p m : ℕ) (t : Fin 45) :
    paf (cyclic p m) t = cyclicPAF p m t.val := by
  unfold paf cyclicPAF
  rw [← fold_sum]
  rfl

theorem certifyC (a b c d e f g h w : ℕ)
    (ok : ∀ i : Fin 45, cyclicPAF a b i.val + cyclicPAF c d i.val +
      cyclicPAF e f i.val + cyclicPAF g h i.val = if i = 0 then (w : ℤ) else 0) :
    Has 180 w := by
  have res := GS.goethals_seidel (w := w) _ _ _ _
    (cyclicGood a b) (cyclicGood c d) (cyclicGood e f) (cyclicGood g h) (by
      intro i
      simp only [cyclicEval]
      exact ok i)
  simpa using res
end Cert

end WM
