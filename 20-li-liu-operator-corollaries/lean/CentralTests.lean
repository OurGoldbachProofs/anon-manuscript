import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralTests

theorem periodicDifference (x y z : ℝ) (hp : y = x) (hm : z = -x) :
    (1+x)*((1+y)-(1+z)) = 2*x^2+2*x := by rw [hp,hm]; ring

theorem signedMass {ι : Type} (s : Finset ι) (f g h : ι → ℝ)
    (hp : ∀ i ∈ s, g i = f i) (hm : ∀ i ∈ s, h i = -f i)
    (low : ℝ) (hs : low ≤ ∑ i ∈ s, f i ^ 2)
    (hc : -(low/2) ≤ ∑ i ∈ s, f i) :
    low ≤ ∑ i ∈ s, (1+f i)*((1+g i)-(1+h i)) := by
  rw [Finset.sum_congr rfl (fun i hi => periodicDifference (f i) (g i) (h i) (hp i hi) (hm i hi)),
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith

theorem restrictionScale (p : ℝ) (hp : 0 < p) :
    (p^4*p^3 = p^7) ∧ (p^3)^2 / p^4 = p^2 := by
  exact ⟨by ring, by field_simp⟩

theorem radius (e x : ℝ) (he : 0 ≤ e) (hx : 0 ≤ x) (hu : x ≤ 2+e) :
    |1-x| ≤ 1+e := by rw [abs_le]; constructor <;> linarith

theorem sharpRadius (e c : ℝ) (he : 0 ≤ e) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 2+e → |1-x| ≤ c) ↔ 1+e ≤ c := by
  constructor
  · intro h
    have h' := (abs_le.mp (h (2+e) (by linarith) le_rfl)).1
    linarith
  · exact fun h x h0 h1 => (radius e x he h0 h1).trans h

theorem productControl {ι : Type} (s : Finset ι) (e : ℝ) (g : ι → ℝ)
    (he : 0 ≤ e) (hl : ∀ i ∈ s, 0 ≤ g i) (hu : ∀ i ∈ s, g i ≤ 2+e) :
    |∏ i ∈ s, (1-g i)| ≤ (1+e)^s.card := by
  classical
  rw [Finset.abs_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h, Finset.card_insert_of_notMem h, pow_succ', mul_comm]
    rw [mul_comm (1+e)]
    exact mul_le_mul (ih (fun i hi => hl i (Finset.mem_insert_of_mem hi))
      (fun i hi => hu i (Finset.mem_insert_of_mem hi)))
      (radius e (g a) he (hl a (by simp)) (hu a (by simp))) (abs_nonneg _) (by positivity)

theorem positiveCycles {ι : Type} (s : Finset ι) (w f : ι → ℝ) (B : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, w i * f i| ≤ (∑ i ∈ s, w i)*B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)

theorem rectangleBound {ι : Type} (s : Finset ι) (u : ι → ℝ) (A : ℝ)
    (h : ∀ i ∈ s, |u i| ≤ A) : ∑ i ∈ s, (u i)^2 ≤ s.card * A^2 := by
  have ht := Finset.sum_le_sum (s:=s) (fun i hi =>
    pow_le_pow_left₀ (abs_nonneg (u i)) (h i hi) 2)
  simpa using ht

theorem spectralRates (p c : ℝ) (hp : p=5/8) :
    ((1-p)/2 = 3/16) ∧ (2*c = (1-p) ↔ c=3/16) := by
  rw [hp]
  constructor
  · norm_num
  · constructor <;> intro <;> linarith

theorem inverseExpansion (D b : ℝ) (hd : D ≠ 0) :
    ((1+b/D)/D)*(D-b) = 1-(b/D)^2 := by
  field_simp
  ring

theorem reversedCosts (i j a b : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ha : a ≤ Real.log (i+j)) (hb : b ≤ Real.log (i+j)) :
    i*a + j*b ≤ (i+j)*Real.log (i+j) := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hi) (mul_le_mul_of_nonneg_left hb hj)

end CentralTests
#print axioms CentralTests.periodicDifference
#print axioms CentralTests.signedMass
#print axioms CentralTests.restrictionScale
#print axioms CentralTests.radius
#print axioms CentralTests.sharpRadius
#print axioms CentralTests.productControl
#print axioms CentralTests.positiveCycles
#print axioms CentralTests.rectangleBound
#print axioms CentralTests.spectralRates
#print axioms CentralTests.inverseExpansion
#print axioms CentralTests.reversedCosts
