import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CoupledSphere
open Finset

-- One joint square, including both colours and the constant feature.
theorem joint (L V Q G R D E : ℝ)
    (h : ∀ t : ℝ, 0 ≤ L*t^2 + 2*t*V + Q)
    (hc : G = Q + R) (hr : 0 ≤ R) (hg : G ≤ 2*D + E) (he : E ≤ 0) :
    2*V-D/36 ≤ 72*L := by
  linarith only [h (-72),hc,hr,hg,he]

theorem lifted {ι κ : Type} (s : Finset ι) (u : Finset κ)
    (f : ι → κ → ℝ) (k : ι → ι → ℝ) (w : ι → ℝ)
    (h : ∀ i j, k i j = ∑ l ∈ u, f i l * f j l) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * k i j := by
  have step (i j : ι) : w i*w j*k i j =
      ∑ l ∈ u, (w i*f i l)*(w j*f j l) := by
    rw [h,mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp_rw [step]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro l _
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

theorem doubleBand (m a b : ℝ)
    (hm : 1 ≤ m)
    (ha : m ≤ a) (hb : a*b ≥ 2*m) (hu : b ≤ 2) (hv : a ≤ 2) :
    ∃ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧
      a = m+(2-m)*s ∧ a*b = 2*m+(2*a-2*m)*t := by
  have interval (x y z : ℝ) (h : x ≤ y) (k : y ≤ z) :
      ∃ r ∈ Set.Icc (0:ℝ) 1, y=x+(z-x)*r := by
    rcases eq_or_lt_of_le (h.trans k) with e|e
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
    have hp := sub_pos.mpr e
    exact ⟨(y-x)/(z-x),⟨div_nonneg (sub_nonneg.mpr h) hp.le,
      (div_le_one hp).mpr (by linarith)⟩,by field_simp; ring⟩
  obtain ⟨s,hs,es⟩ := interval _ _ _ ha hv
  obtain ⟨t,ht',et⟩ := interval (2*m) (a*b) (2*a) hb
    (by nlinarith only [hu, mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr hu)])
  exact ⟨s,t,hs,ht',es,et⟩

theorem clip (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 4) :
    x*y ≤ 4*x := by linarith only [mul_le_mul_of_nonneg_left hy hx]

theorem envelope (x Z f U B : ℝ) (hB : 0 ≤ B) (hZ : -B ≤ Z)
    (hu : U ≤ Real.exp x) (hv : Real.exp x ≤ U+x^32/263130836933693530167218012160000000)
    (h : 0 ≤ f+U*Z-B*x^32/263130836933693530167218012160000000) :
    0 ≤ Real.exp (-x)*f + Z := by
  have hp := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ Z+B by linarith)
  rw [Real.exp_neg]
  apply nonneg_of_mul_nonneg_right _ (Real.exp_pos x)
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos x).ne',one_mul]
  linarith only [h,hp,mul_le_mul_of_nonneg_right hv hB]
end CoupledSphere
#print axioms CoupledSphere.joint
#print axioms CoupledSphere.lifted
#print axioms CoupledSphere.doubleBand
#print axioms CoupledSphere.clip
#print axioms CoupledSphere.envelope
