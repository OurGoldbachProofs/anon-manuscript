import BostonMarkinMinimalRamificationLifting.BmrLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R] {c m n : ℕ}

def zassenhaus (R ι : Type) [CommRing R] (c n : ℕ) : Subgroup (Magnus R ι c)ˣ where
  carrier := {u | filtered n (u.val-1)}
  one_mem' := by
    change filtered n ((1:Magnus R ι c)-1)
    rw [sub_self]
    exact filtered_zero n
  mul_mem' := by
    intro a b ha hb
    change filtered n (a.val * b.val - 1)
    rw [show a.val * b.val - 1 = (a.val-1) * b.val - (0-(b.val-1)) by noncomm_ring]
    exact filtered_sub (filtered_right ha _) (filtered_sub (filtered_zero _) hb)
  inv_mem' := by
    intro a ha
    change filtered n ((a⁻¹).val - 1)
    rw [show (a⁻¹).val - 1 = 0 - (a.val-1) * (a⁻¹).val by
      rw [sub_mul, Units.mul_inv, one_mul]; abel]
    exact filtered_sub (filtered_zero _) (filtered_right ha _)

theorem z_mono (h : m ≤ n) : zassenhaus R ι c n ≤ zassenhaus R ι c m :=
  fun _ hx => filtered_weaken hx h

theorem z_mem (a : (Magnus R ι c)ˣ) : a ∈ zassenhaus R ι c n ↔ filtered n (a.val-1) :=
  Iff.rfl

end BostonMarkinMinimalRamificationLifting

end
