import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 85000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 4096

namespace TwoLargeExponents
open OddHilbert

def row47 : Entry := ⟨68820877,14926584,2,42,0⟩
def row53 : Entry := ⟨515349127,231082921,4,27,0⟩

theorem sign47 : valid 47 2 row47 := by decide +kernel

theorem sign53 : valid 53 2 row53 := by decide +kernel

theorem chart47 : guard 47 2 row47.q ∧
    ∀ i ∈ List.range (47*47), wild 47 2 row47.q i 1 → i % 47 = 14 := by
  decide +kernel

theorem obstruction47 :
    row47.q.Prime ∧ row47.t ^ 47 % row47.q = 2 ∧
    (∀ m, fieldLog 47 row47 m ↔ m = 42) ∧ ¬fieldLog 47 row47 46 ∧
    ∀ x y z : ℤ, IsCoprime x y → x^47 - (2:ℕ)*y^47 = row47.q*z^47 →
      IsUnit (y : ZMod (47*47)) ∧ IsUnit (z : ZMod (47*47)) ∧ x ≡ 14*y [ZMOD 47] := by
  have hq : row47.q.Prime := by norm_num [row47]
  have hh := fieldLog_iff (by decide) (by decide +kernel) sign47 hq
  refine ⟨hq,by decide,hh,fun hz => (by decide : 46 ≠ row47.E) ((hh 46).mp hz),?_⟩
  intro x y z hc he
  obtain ⟨hy,hz,i,hi,hw,hx⟩ := integral_normalize (by decide) chart47.1 hc he
  have h : i ≡ 14 [MOD 47] := chart47.2 i (List.mem_range.mpr hi) hw
  have h' : (i : ℤ) ≡ 14 [ZMOD 47] := Int.natCast_modEq_iff.mpr h
  refine ⟨hy,hz,?_⟩
  rw [mul_comm (14:ℤ)]
  exact (hx.of_dvd (by decide : (47:ℤ) ∣ ↑((47:ℕ)*47))).trans (h'.mul_left y)

theorem chart53 : singleClass 53 := by decide +kernel

theorem obstruction53 : direct 53 row53 := by
  refine direct_of_valid chart53 (by norm_num [row53]) ?_ ?_ ?_ sign53 ?_
  all_goals decide +kernel

#print axioms sign47
#print axioms sign53
#print axioms chart47
#print axioms chart53
#print axioms obstruction47
#print axioms obstruction53
end TwoLargeExponents
