import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MovingMass

theorem bigRatio {ι : Type} (S : Finset ι) (b w : ι → ℝ)
    (C : ℝ) (h : ∀ i ∈ S, C * b i ≤ w i)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    C * (∑ i ∈ S, b i*w i) ≤ ∑ i ∈ S, (w i)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right (h i hi) (hw i hi)

theorem goodRatio (u v w C : ℝ)
    (h : v ≤ 2*u) (hC : 0 ≤ C) (hw : w ≤ C*v) :
    v^2*w ≤ 2*C*u*v^2 := by
  have h' := mul_le_mul_of_nonneg_left h hC
  nlinarith only [mul_le_mul_of_nonneg_left (hw.trans h') (sq_nonneg v)]

theorem monotoneMoment {ι : Type} (k : ℕ)
    (T : Finset (Fin k → ι)) (a b : ι → ℝ) (z : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ z * b i) :
    (∑ t ∈ T, ∏ j, a (t j)) ≤ z^k * (∑ t ∈ T, ∏ j, b (t j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  calc
    _ ≤ ∏ j, z * b (t j) := Finset.prod_le_prod₀ (fun j _ => ha (t j))
      (fun j _ => hab (t j))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem singleReplacement (a b d : ℝ) (k : ℕ) (hk : 0 < k)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hm : a^k ≤ a^(k-1)*b+d^k) : a ≤ b+d := by
  by_contra! h
  have hp : 0 < a := by linarith
  have he : a^k = a^(k-1)*a := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have he' : d^k = d^(k-1)*d := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have h₁ := mul_lt_mul_of_pos_left h (pow_pos hp (k-1))
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hd (show d ≤ a by linarith) (k-1)) hd
  linarith

theorem optimizedOrder (t l p : ℝ)
    (hp : 3*l ≤ p*t) (hr : p*t ≤ 3*l+2*t) (hu : 2*t ≤ l) :
    l - p*t/2 ≤ -(p*t)/6 ∧ -2*l + (p/2-1)*t ≤ -(p*t)/8 := by
  constructor <;> linarith

theorem smallCell (u l : ℝ) (h : l/2 ≤ u) :
    l/6-u/2 ≤ -l/12 := by linarith

theorem exponentCost (R L : ℝ) :
    L-(L/2+R/8) = (4*L-R)/8 ∧
    (2*L-R+2*(L/2+R/8))/6 = (4*L-R)/8 := by
  constructor <;> ring

theorem offDiagonal (x y a b : ℝ) (hx : x ≤ a) (hy : y ≤ b) :
    x+y ≤ a+b := by linarith

end MovingMass
#print axioms MovingMass.bigRatio
#print axioms MovingMass.goodRatio
#print axioms MovingMass.monotoneMoment
#print axioms MovingMass.singleReplacement
#print axioms MovingMass.optimizedOrder
#print axioms MovingMass.smallCell
#print axioms MovingMass.exponentCost
#print axioms MovingMass.offDiagonal
