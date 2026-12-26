import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MovingEnergy

/-- The energy comparison uses the same additive quadruples on both sides. -/
theorem energyComparison {ι : Type} (s : Finset ι) (a b : ι → ℝ) (M : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, a i ≤ M^4) :
    (∑ i ∈ s, a i*b i)^2 ≤
    ((∑ i ∈ s, a i) * M^4) * ∑ i ∈ s, (b i)^2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hc i hi) (ha i hi)

/-- A power-four dual test, without taking fractional powers. -/
theorem dualTest {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i*g i)^4 ≤
      (∑ i ∈ s, f i)^2 * (∑ i ∈ s, (f i)^2) * ∑ i ∈ s, (g i)^4 := by
  have h : (∑ i ∈ s, f i*g i)^2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, f i*(g i)^2 := by
    have u := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (f i))
      (fun i => Real.sqrt (f i) * g i)
    have a : ∀ i ∈ s, Real.sqrt (f i) * (Real.sqrt (f i)*g i) = f i*g i :=
      fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hf i hi)]
    have b : ∀ i ∈ s, Real.sqrt (f i)^2 = f i := fun i hi => Real.sq_sqrt (hf i hi)
    have c : ∀ i ∈ s, (Real.sqrt (f i)*g i)^2 = f i*(g i)^2 :=
      fun i hi => by rw [mul_pow,b i hi]
    rwa [Finset.sum_congr rfl a,Finset.sum_congr rfl b,Finset.sum_congr rfl c] at u
  calc
    _ = ((∑ i ∈ s, f i*g i)^2)^2 := by ring
    _ ≤ ((∑ i ∈ s, f i) * ∑ i ∈ s, f i*(g i)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = (∑ i ∈ s, f i)^2 * (∑ i ∈ s, f i*(g i)^2)^2 := mul_pow _ _ _
    _ ≤ (∑ i ∈ s, f i)^2 * ((∑ i ∈ s, (f i)^2) * ∑ i ∈ s, ((g i)^2)^2) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq s f (fun i => (g i)^2)) (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

theorem collision (L R : ℝ) (h : 1 ≤ L) (hr : L^4 ≤ R) (e : ℕ)
    (_he : 1 ≤ e) (_ht : e ≤ 4) : L^(2*(4-e)) ≤ R^(4-e) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _)
    ((pow_le_pow_right₀ h (show 2 ≤ 4 by decide)).trans hr) (4-e)

theorem logBudget (L R b v : ℝ) (hl : 0 < L) (hr : 0 < R)
    (hm : v^2 ≤ L^4/R) (hh : b^4 ≤ L*v^2) :
    b^4*R ≤ L^5 := by
  calc
    _ ≤ L*v^2*R := mul_le_mul_of_nonneg_right hh hr.le
    _ ≤ L*(L^4/R)*R := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm hl.le) hr.le
    _ = L^5 := by field_simp

theorem phaseBudget (X H q t : ℝ) (hX : 0 < X) (hH : 0 < H)
    (_hq : 0 < q) (h : q*Real.sqrt X ≤ H)
    (ht : |t| *q*H ≤ Real.sqrt X) :
    q*X*(1+|t| *H^2/X) ≤ 2*H*Real.sqrt X := by
  have hx := Real.sq_sqrt hX.le
  calc
    _ = q*Real.sqrt X*Real.sqrt X + |t| *q*H*H := by
      rw [mul_add, mul_one, show q*X*(|t| *H^2/X) = |t| *q*H*H by field_simp]
      nlinarith only [congrArg (fun u => q*u) hx]
    _ ≤ H*Real.sqrt X + Real.sqrt X*H := add_le_add
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_right ht hH.le)
    _ = _ := by ring

theorem shortThreshold (k : ℝ) : 1/4+k/2 < k ↔ 1/2 < k := by
  constructor <;> intro <;> linarith

theorem aspectRatio (u v : ℝ) (hu : 1/2 < u) (hv : u ≤ v) :
    1/2+v+u < v+2*u ∧ 1/2 < (u+v)/2 := by constructor <;> linarith

end MovingEnergy
#print axioms MovingEnergy.energyComparison
#print axioms MovingEnergy.dualTest
#print axioms MovingEnergy.collision
#print axioms MovingEnergy.logBudget
#print axioms MovingEnergy.phaseBudget
#print axioms MovingEnergy.shortThreshold
#print axioms MovingEnergy.aspectRatio
