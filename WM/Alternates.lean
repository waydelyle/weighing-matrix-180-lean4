module

public import WM.Weights0
public import WM.OD

@[expose] public section

namespace WeighingMatrix

open WM

theorem w167_cyclic : Has 180 167 := by
  apply Cert.certifyC 17735377133827 17380275477756 28419932301031 2357803338000 11449724757396 23734647331435 3575180586310 27133835575472 167
  decide +kernel

end WeighingMatrix

namespace WM

private def codes (i j : ℕ) := (1286994948527184984996976392466408980392230449894493902503796964195659762025412297216023726351978376958562342142374092029148116440 >>> (3 * (12*i+j))) % 8
private def blocks (a : Fin 4) (x y : ℕ) : ℤ :=
  Cert.val 751564158062118930 401348544814389224
    (15*a.val + (if a.val = 3 then y+15-x else 30-x-y)%15)

end WM

namespace WeighingMatrix

open WM

theorem w168_od12 : Has 180 168 := by
  apply OD.design (m := 15) (n := 12) (fun a => if a.val < 2 then 1 else if a.val = 2 then 2 else 8) rfl codes blocks
  · intro a x y
    unfold blocks Cert.val
    split_ifs <;> simp [Sign3]
  · decide +kernel
  · decide +kernel
  · decide +kernel

end WeighingMatrix
