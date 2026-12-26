import CondensedCrown.FakeUnit
import CondensedZenith.FakeBudget

noncomputable section
open Finset Module Submodule
open scoped RealInnerProductSpace Classical
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
namespace CondensedCrown.Clips

open CondensedZenith.Fake

def lo : ℝ := 925620280630173/10^15
def hi : ℝ := 925620280630174/10^15
def deficit (x : ℝ) := 8*x^3 - (1+2*x+4*x^2)

lemma increasing {x y : ℝ} (hx : 9/10 ≤ x) (hy : x < y) :
    deficit x < deficit y := by
  have h : 0 < 8*(y^2+x*y+x^2)-2-4*(x+y) := by
    nlinarith only [hx,hy,sq_nonneg (y-1),sq_nonneg (x-1),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hx.trans hy.le))]
  unfold deficit
  linarith only [mul_pos (sub_pos.mpr hy) h]

theorem bracket :
    endpoint < lo ∧ lo < hi ∧ hi < 1 ∧
    deficit (2-1/lo) < 0 ∧ 0 < deficit (2-1/hi) ∧
    ∃! x : ℝ, 9/10 ≤ x ∧ deficit x = 0 := by
  have hs : deficit (2-1/lo) < 0 := by norm_num [lo,deficit]
  have ht : 0 < deficit (2-1/hi) := by norm_num [hi,deficit]
  have hf : Continuous deficit := by unfold deficit; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show 2-1/lo ≤ 2-1/hi by norm_num [lo,hi])
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hs.le,ht.le⟩)
  have ha : 9/10 ≤ x := (by norm_num [lo] : 9/10 ≤ 2-1/lo).trans hx.1
  refine ⟨by norm_num [lo,endpoint],by norm_num [lo,hi],by norm_num [hi],hs,ht,
    x,⟨ha,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  rcases lt_trichotomy y x with h|h|h
  · linarith only [increasing hy h,hy',he]
  · exact h
  linarith only [increasing ha h,hy',he]

theorem sharpened (x e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/10^18) :
    paired (2-1/lo) (1/2) x e := by
  apply all_levels (by norm_num [lo]) he
  have ht : paid (2-1/lo) (1/2) (1/10^18) := by norm_num [lo,paid,CondensedZenith.Fake.slope]
  unfold paid at ht ⊢
  exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num [lo,CondensedZenith.Fake.slope]))

end CondensedCrown.Clips
