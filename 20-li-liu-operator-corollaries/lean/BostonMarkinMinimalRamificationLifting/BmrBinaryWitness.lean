import BostonMarkinMinimalRamificationLifting.BmrDyadicLog
import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps
import BostonMarkinMinimalRamificationLifting.BmrAffineBracket
import BostonMarkinMinimalRamificationLifting.BmrJetRelation
import BostonMarkinMinimalRamificationLifting.BmrMarkRelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem jet_y_fourth : jetY ^ 4 = 1 := by
  rw [show (4:ℕ) = 2+2 from rfl, pow_add, pow_two]
  change jetMul (jetMul jetY jetY) (jetMul jetY jetY) = ⟨0,0,0,0,0,0,0⟩
  ext <;> simp [jetMul, jetY] <;> decide

theorem wheel_power (c k : ℕ) : 1 + 4 * ((wheel c)^k).b = (5 : ZMod (4^c))^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    change 1+4*(0:ZMod (4^c)) = 1
    ring
  | succ n ih =>
    rw [pow_succ,pow_succ,←ih]
    change 1 + 4 * (rotorMul _ _).b = _
    simp only [rotorMul, wheel]
    ring

theorem pure_pair {c : ℕ} (hc : 3 ≤ c) (m d : ℕ) :
    ∃ y : model c m d, y * inertia c m none * y⁻¹ = inertia c m none ^ 113 := by
  obtain ⟨k,hk,hd⟩ := exponent_for_rotor hc
  refine ⟨inertia c m (some none)^k,?_⟩
  apply diagonal_ext <;> rw [map_mul,map_mul,map_inv,map_pow,map_pow]
  · change jetY^k * jetX * (jetY^k)⁻¹ = jetX^113
    obtain ⟨j,rfl⟩ := hd
    rw [pow_mul,jet_y_fourth,one_pow]
    exact jet_relation 1 rfl rfl rfl
  · exact (rotor_koch (wheel c ^ k) 113).mpr ((wheel_power c k).trans hk)
  · exact mark_fixed _ (tame_mark _ (by simp)) _ 113 (by decide)

end BostonMarkinMinimalRamificationLifting

end
