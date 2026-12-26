import Poisson.StateBlend
import Poisson.Matrix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Poisson.Joint
open Finset

/-- Linear interpolation at a knot and its reflection retains the product bound. -/
theorem reflected (a b c d t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : a*c = 1) (hb : b*d = 1) (hab : a ≤ b) (hdc : d ≤ c) :
    1 ≤ ((1-t)*a+t*b)*((1-t)*c+t*d) := by
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdc))
  calc
    1 = (1-t)*(a*c) + t*(b*d) := by rw [ha,hb]; ring
    _ ≤ _ := by linarith only [h]

theorem priceCondition (p : ℝ → ℝ) (h : MonotoneOn p (Set.Icc 0 1))
    (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ p s) (hm : 1 ≤ p s*p (1-s)) (hc : 1 ≤ s+t) :
    1 ≤ p s*p t := by
  have hk : 1-s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact hm.trans (mul_le_mul_of_nonneg_left (h hk ht (by linarith)) hp)

variable {ι : Type} [Fintype ι]

/-- The exact variance under the outer mixture weights. -/
theorem variance (t v : ι → ℝ) (m : ℝ) (ht : ∑ i, t i = 1)
    (hm : ∑ i, t i*v i = m) :
    ∑ i, t i*(v i-m)^2 = ∑ i, t i*(v i)^2 - m^2 := by
  calc
    _ = ∑ i, (t i*(v i)^2 - t i*v i*(2*m) + t i*m^2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ht, hm]; ring

/-- Only the unsigned event is split inside the composite block. -/
theorem event (t v : ι → ℝ) (m g : ℝ) (ht : ∑ i, t i = 1)
    (hn : ∀ i, 0 ≤ t i) (hm : ∑ i, t i*v i = m) (hg : 0 ≤ g) :
    2*g*m^2 ≤ ∑ i, t i*(2*g*(v i)^2) := by
  have hh := variance t v m ht hm
  have he : 0 ≤ ∑ i, t i*(v i-m)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hn i) (sq_nonneg _)
  calc
    _ ≤ 2*g*(∑ i, t i*(v i)^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh,he]) (by positivity)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring

/-- The composite block enters this sum once. Its sign price also enters once. -/
theorem outer (t v : ι → ℝ) (m g w : ℝ) (ht : ∑ i, t i = 1)
    (hn : ∀ i, 0 ≤ t i) (hm : ∑ i, t i*v i = m) (hg : 0 ≤ g) (hw : -1 ≤ w) :
    (2*g+w/2)*m^2 + m^2/2 ≤
      ∑ i, t i*((2*g+w/2)*(v i)^2+(v i)^2/2) := by
  have h := event t v m (g+(w+1)/4) ht hn hm (by linarith)
  convert h using 1
  · ring
  · apply sum_congr rfl; intro i _; ring

/-- The ordered-pair formula keeps the sign of the outer variance available. -/
theorem differences (t v : ι → ℝ) (m : ℝ) (ht : ∑ i, t i = 1)
    (hm : ∑ i, t i*v i = m) :
    ∑ i, ∑ j, t i*t j*(v i-v j)^2 = 2*((∑ i, t i*(v i)^2)-m^2) := by
  have row (i : ι) :
      ∑ j, t i*t j*(v i-v j)^2 =
      t i*(v i)^2 - t i*v i*(2*m) + t i*(∑ j, t j*(v j)^2) := by
    calc
      _ = ∑ j, (t i*(v i)^2*t j - (2*t i*v i)*(t j*v j) + t i*(t j*(v j)^2)) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ht, hm]
        ring
  simp_rw [row]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ht, hm]
  ring

theorem refund (t v : ι → ℝ) (m g w : ℝ) (ht : ∑ i, t i = 1)
    (hn : ∀ i, 0 ≤ t i) (hm : ∑ i, t i*v i = m) (hg : 0 ≤ g) :
    (2*g+w/2)*m^2 + m^2/2 +
      (1+w)/4*(∑ i, ∑ j, t i*t j*(v i-v j)^2) ≤
      ∑ i, t i*((2*g+w/2)*(v i)^2+(v i)^2/2) := by
  rw [differences t v m ht hm]
  calc
    _ = 2*g*m^2+(1+w)/2*(∑ i, t i*(v i)^2) := by ring
    _ ≤ _ := by
      apply (add_le_add_left (event t v m g ht hn hm hg) _).trans_eq
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring

/-- A supporting linear functional for the price of the unnormalized block. -/
theorem minorant (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y/b - a*y^2/b^2 ≤ x^2/a := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

/-- A tangent bound for the quadratic term on the weight simplex. -/
theorem tangent (u v uv : ℝ) (hn : u-2*uv+v ≤ 0) :
    u ≤ 2*uv-v := by linarith

theorem cap (t r d : ι → ℝ) (s p : ℝ) (ht : ∀ i, 0 ≤ t i)
    (hl : s ≤ ∑ i, t i*r i) (hr : ∀ i, r i ≤ p*d i) :
    s ≤ p*(∑ i, t i*d i) := by
  rw [mul_sum]
  apply hl.trans
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (hr i) (ht i)).trans_eq (by ring)

#print axioms reflected
#print axioms priceCondition
#print axioms variance
#print axioms event
#print axioms outer
#print axioms differences
#print axioms refund
#print axioms minorant
#print axioms tangent
#print axioms cap
end Poisson.Joint
