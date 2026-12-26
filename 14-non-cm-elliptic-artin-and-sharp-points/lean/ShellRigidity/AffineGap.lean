import RootWindow
import DeterminantWindow
import SexticEnvelope
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

namespace AffineGap
open Finset

theorem shell {ι : Type} (s : Finset ι) (x : ι → ℝ) (u r : ℝ)
    (hn : s.card=72) (hu : 523 ≤ u) (hr : 0 < r)
    (hw : ∀ i ∈ s, 494 ≤ u*(1+x i) ∧ u*(1+x i) ≤ 562)
    (hz : ∑ i ∈ s, x i = 0) (hq : ∑ i ∈ s, x i^2 = 3*r) :
    r ≤ 21/200 ∧ (∑ i ∈ s, x i^3)/72 ≤ r/300-25*r^2/1152 := by
  constructor
  · have h : 0 ≤ ∑ i ∈ s,
        ((562-u)*(u-494) + ((1056-2*u)*u)*x i + (-u^2)*x i^2) := by
      apply sum_nonneg
      intro i hi
      obtain ⟨a,b⟩ := hw i hi
      linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
    simp only [sum_add_distrib,← mul_sum,hz,hq,sum_const,nsmul_eq_mul,hn,Nat.cast_ofNat] at h
    exact RootWindow.variance _ _ hu (by linarith only [h]) hr.le
  · refine SexticEnvelope.rootThird _ _ _ hn ?_ hz hq
    intro i hi
    apply le_of_mul_le_mul_left _ (show 0 < u by linarith)
    linarith only [(hw i hi).2,hu]

theorem spectrum (l : Fin 6 → ℝ) (r : ℝ)
    (hs : r ≤ 21/200) (hz : ∑ i, l i = 0) (hq : ∑ i, l i^2 = r) :
    (∀ i, l i^2 ≤ 5*r/6) ∧ (∀ i, -(3/10) ≤ l i) ∧ |∑ i, l i^3| ≤ 3*r/10 := by
  have h (i : Fin 6) : l i ^ 2 ≤ 5*r/6 := by
    have ha : (l i+l i/5)^2 ≤ ∑ j, (l j+l i/5)^2 :=
      single_le_sum (f := fun j => (l j+l i/5)^2)
        (fun j _ => sq_nonneg _) (mem_univ i)
    have he (j : Fin 6) : (l j+l i/5)^2 =
        l j^2 + (2*l i/5)*l j + (l i/5)^2 := by ring
    simp only [he,sum_add_distrib,← mul_sum,hz,hq,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] at ha
    linarith only [ha]
  have hb (i : Fin 6) : |l i| ≤ 3/10 := by
    rw [abs_le]
    constructor <;> nlinarith [h i]
  refine ⟨h,fun i => (abs_le.mp (hb i)).1,?_⟩
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (3/10)*(l i)^2 := by
      apply sum_le_sum
      intro i _
      rw [show (l i)^3=l i*(l i)^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (l i))]
      exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
    _ = _ := by rw [← mul_sum,hq]; ring

-- The only analytic inputs are the four moments and the normalized energy sum.
theorem strict {ι : Type} (s : Finset ι) (x p : ι → ℝ) (l : Fin 6 → ℝ) (u r a V : ℝ)
    (hn : s.card=72) (hu : 523 ≤ u) (hr : 0 < r)
    (hw : ∀ i ∈ s, 494 ≤ u*(1+x i) ∧ u*(1+x i) ≤ 562)
    (hz : ∑ i ∈ s, x i = 0) (hq : ∑ i ∈ s, x i^2 = 3*r)
    (ltz : ∑ i, l i = 0) (ltq : ∑ i, l i^2 = r) (ha : 1/2 ≤ a) (hb : a ≤ 3/5)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 < 1+x i)
    (mass : HasSum p 1) (avg : HasSum (fun i => p i*x i) 0)
    (var : HasSum (fun i => p i*x i^2) (r/24))
    (third : HasSum (fun i => p i*x i^3)
      ((1-a)*(∑ i, l i^3)/60 + a*((∑ i ∈ s, x i^3)/72)))
    (cost : HasSum (fun i => p i*(1/(1+x i)^4)) V) :
    Real.exp ((2/3)*∑ i, -Real.log (1+l i)) + r/250 < V := by
  obtain ⟨hs,hh⟩ := shell s x u r hn hu hr hw hz hq
  obtain ⟨h₁,h₂,h₃⟩ := spectrum l r hs ltz ltq
  have hd := DeterminantWindow.logSum univ l r _ (fun i _ => h₂ i)
    ltz ltq rfl (fun i _ => h₁ i)
  have he := DeterminantWindow.determinant _ _ _ hr.le hs h₃ hd
  have ht := SexticEnvelope.weighted p x _ _ V hp hx mass avg var third cost
  apply SexticEnvelope.rigidity _ _ _ _ _ _ _ hr hs _ ha hb hh rfl ht he
  linarith only [(abs_le.mp h₃).1]

end AffineGap

#print axioms AffineGap.shell
#print axioms AffineGap.spectrum
#print axioms AffineGap.strict
