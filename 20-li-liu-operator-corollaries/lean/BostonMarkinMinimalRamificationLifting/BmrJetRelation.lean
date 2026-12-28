import BostonMarkinMinimalRamificationLifting.BmrJetBracket

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem jet_centralizes (g : Jet) (hy : g.y = 0) (hu : g.xy = 0) (hv : g.yy = 0) :
    g * jetX = jetX * g := by
  change jetMul g jetX = jetMul jetX g
  ext <;> simp [jetMul,jetX,hy,hu,hv, add_comm]

theorem jet_fourth : jetX ^ 4 = 1 := by
  rw [show (4:ℕ) = 2+2 from rfl, pow_add, pow_two]
  change jetMul (jetMul jetX jetX) (jetMul jetX jetX) = ⟨0,0,0,0,0,0,0⟩
  ext <;> simp [jetMul, jetX] <;> decide

theorem jet_relation (g : Jet) (hy : g.y = 0) (hu : g.xy = 0) (hv : g.yy = 0) :
    g * jetX * g⁻¹ = jetX ^ 113 := by
  rw [jet_centralizes g hy hu hv, mul_inv_cancel_right,
    show (113:ℕ) = 4*28+1 from rfl, pow_succ, pow_mul, jet_fourth, one_pow, one_mul]

end BostonMarkinMinimalRamificationLifting

end
