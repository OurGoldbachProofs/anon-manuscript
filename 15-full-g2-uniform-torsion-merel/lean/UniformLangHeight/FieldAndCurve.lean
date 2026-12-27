import Mathlib
import UniformLangHeight.TranslateIntersection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.FieldAndCurve

/-- Local length bound from annihilation by the different. -/
def TraceLengths {ι : Type*} (g : ℕ) (len diff : ι → ℕ) : Prop :=
  ∀ i, len i ≤ g * diff i

theorem sumTrace {ι : Type*} {g : ℕ} {len diff : ι → ℕ}
    (h : TraceLengths g len diff) (S : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ S, w i * len i ≤ (g:ℝ) * ∑ i ∈ S, w i * diff i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h' : (len i:ℝ) ≤ g*(diff i:ℝ) := by exact_mod_cast h i
  exact (mul_le_mul_of_nonneg_left h' (hw i)).trans_eq (by ring)

def TowerLaw (base ext rel : ℝ) : Prop := ext = base+rel

def CompositumBound (K E L : ℝ) : Prop := L ≤ K+E

theorem relativeCost {K E L δ c H : ℝ}
    (ht : TowerLaw K L δ) (hc : CompositumBound K E L) (hd : E ≤ c*H) :
    δ ≤ c*H := by
  unfold TowerLaw at ht
  unfold CompositumBound at hc
  linarith only [ht,hc,hd]

/-- Replacing the field of definition must account for lost truncated contacts. -/
theorem restoreContacts {a b n m diff : ℝ} (ht : TowerLaw a b diff)
    (h : n-m ≤ diff) : a+n ≤ b+m := by
  unfold TowerLaw at ht
  linarith only [ht,h]

/-- A fixed smoothing in the short-interval estimate. Fields are parameters,
and the discriminant is retained. -/
def SmoothedClassBound {K : Type*} (weighted main error : K → ℝ) : Prop :=
  ∀ L, |weighted L - main L| ≤ error L

theorem positiveWeight {K : Type*} {weighted main error : K → ℝ}
    (h : SmoothedClassBound weighted main error) {L : K} (he : error L < main L) :
    0 < weighted L := by
  linarith only [(abs_le.mp (h L)).1,he]

variable {X G : Type*} [AddCommGroup G]

/-- At most the indicated number of geometric points lie in each
proper subgroup intersection with the translated curve. -/
def CurveIntersection (f : X → G) (J : AddSubgroup G) (B : ℕ) : Prop :=
  ∀ T : Finset X, (∀ x ∈ T, f x ∈ J) → T.card ≤ B

theorem curveGap {f : X → G} {J : AddSubgroup G} {B : ℕ} {q : G → ℝ}
    {t : ℝ} {R : AddSubgroup G} (hc : CurveIntersection f J B)
    (hs : ∀ x ∈ R, q x ≤ t → x ∈ J) (T : Finset X)
    (hr : ∀ x ∈ T, f x ∈ R) :
    (T.filter fun x => q (f x) ≤ t).card ≤ B := by
  apply hc
  intro x hx
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
  exact hs _ (hr x h1) h2

theorem changeCenter {q : G → ℝ} {t : ℝ}
    (h : TranslateIntersection.QuadraticBound q)
    {x y z : G} (hx : q (x-z) ≤ t) (hy : q (y-z) ≤ t) : q (x-y) ≤ 4*t := by
  have hs := h.2.2 (x-z) (-(y-z))
  rw [h.2.1, show x-z+ -(y-z) = x-y by abel] at hs
  linarith only [hs,hx,hy]

end UniformLangHeight.FieldAndCurve

#print axioms UniformLangHeight.FieldAndCurve.sumTrace
#print axioms UniformLangHeight.FieldAndCurve.relativeCost
#print axioms UniformLangHeight.FieldAndCurve.restoreContacts
#print axioms UniformLangHeight.FieldAndCurve.positiveWeight
#print axioms UniformLangHeight.FieldAndCurve.curveGap
#print axioms UniformLangHeight.FieldAndCurve.changeCenter
