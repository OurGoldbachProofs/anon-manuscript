import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RefundMultiplicity

theorem remainingPair (x y u v z : ℝ)
    (h : 288 ≤ x+y) (hu : x+y+u < 396) (hv : x+y+v < 396)
    (hz : x+y+z < 396) (ht : 870 ≤ x+y+u+v+z) : False := by
  linarith

theorem sumCredit {α : Type*} (s : Finset α) (p : α → ℝ) (n : α → ℕ)
    (hn : ∀ i ∈ s, n i ≤ 2) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, (n i : ℝ)*p i/2 ≤ ∑ i ∈ s, p i := by
  apply Finset.sum_le_sum
  intro i hi
  have h : (n i : ℝ) ≤ 2 := by exact_mod_cast hn i hi
  nlinarith [hp i hi]

theorem gate (x y t a b c : ℝ) (ha : a ≤ x+1) (hb : y ≤ b)
    (hb' : b ≤ y+1) (hc : c ≤ t+1) (hx : x ≤ a)
    (h : x+1 ≤ y+78) (h' : y+t+2 ≤ x+78) :
    a ≤ b+78 ∧ b+c ≤ a+78 := by constructor <;> linarith

theorem starCentre (x y u v p S a : ℝ) (ht : S = p+x+y+u+v)
    (hu : x+y+u < a) (hv : x+y+v < a) (h : y ≤ x) (hs : u ≤ y) :
    S-a < p+u ∧ S-a < p+v ∧ S-a < p+x ∧ S-a < p+y := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem starCredit (a b c : ℝ) (ha : a ≤ 2) :
    2*a+b+c ≤ a+b+c+(2*4-6) := by linarith

theorem oneLarge (x y u v : ℝ) (h : 288 ≤ x+y)
    (hu : 78 ≤ u) (hv : 78 ≤ v) (hs : x+y+u+v < 396) : False := by
  linarith

theorem singleton (x y u v : ℝ) (h : y ≤ x) (hs : x+u < y+v)
    (hu : v ≤ u) : False := by linarith

theorem truncatedCube (v w p q r s : ℝ)
    (hw : 0 ≤ w) (he : w ≤ v)
    (hp : 0 ≤ p) (hf : p+q+r+s ≥ 0) :
    0 ≤ (v*p + w*(q+r+s)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr he) hp, mul_nonneg hw hf]

theorem bracket :
    (910626:ℚ)/1000000 - 396/435 = 4077/14500000 ∧
    (910626:ℚ)/1000000 - 396/435 < 3/10000 := by norm_num

end RefundMultiplicity

#print axioms RefundMultiplicity.remainingPair
#print axioms RefundMultiplicity.sumCredit
#print axioms RefundMultiplicity.gate
#print axioms RefundMultiplicity.starCentre
#print axioms RefundMultiplicity.starCredit
#print axioms RefundMultiplicity.oneLarge
#print axioms RefundMultiplicity.singleton
#print axioms RefundMultiplicity.truncatedCube
#print axioms RefundMultiplicity.bracket
