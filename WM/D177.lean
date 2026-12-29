module

public import WM.OD

@[expose] public section

namespace WM

private def codes (i j : ℕ) := (381924090854841813505973647769833899481276232599031357651272529999673268826595792597171151511878845508981693497030127003430465672 >>> (3 * (12*i+j))) % 8
private def blocks (a : Fin 4) (x y : ℕ) : ℤ :=
  Cert.val 1102201683033507696 50719821573339271
    (15*a.val + (if a.val = 0 then y+15-x else 30-x-y)%15)

theorem w177 : Has 180 177 := by
  apply OD.design (m := 15) (n := 12) (fun _ => 3) rfl codes blocks
  · intro a x y
    unfold blocks Cert.val
    split_ifs <;> simp [Sign3]
  · decide +kernel
  · decide +kernel
  · decide +kernel

end WM
