module
public import DualSmaleMeanValue.DsmDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

def Good (A B : ℂ) : Prop := A ≠ 0 ∧ ‖B‖ ≤ ‖A‖

lemma descend {A B U V z : ℂ} (hz : ‖z‖ ≤ 1) (h : Good U V)
    {a b g : ℝ} (ha : b^2 < a^2) (hg : g ≠ 0)
    (e : a*A-b*B = g*U) (f : a*B-b*A = g*z*V) : Good A B := by
  have eq : ‖a*A-b*B‖^2 - ‖a*B-b*A‖^2 = (a^2-b^2)*(‖A‖^2-‖B‖^2) := by
    simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,ofReal_im,ofReal_re]
    ring
  rw [e,f] at eq
  have hle : ‖(g:ℂ)*z*V‖ ≤ ‖(g:ℂ)*U‖ := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hz) h.2
      (norm_nonneg _) (norm_nonneg _)
  have hp : 0 ≤ ‖A‖^2 - ‖B‖^2 := nonneg_of_mul_nonneg_right
    (by rw [← eq]; nlinarith [norm_nonneg ((g:ℂ)*z*V)]) (sub_pos.mpr ha)
  have hb : ‖B‖ ≤ ‖A‖ := by nlinarith [norm_nonneg A]
  refine ⟨?_,hb⟩
  intro he
  have he' : B = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [he,norm_zero] using hb) (norm_nonneg _))
  rw [he,he',mul_zero,mul_zero,sub_zero] at e
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hg) h.1 e.symm

set_option maxHeartbeats 1000000 in
lemma schur_nine {z : ℂ} (hz : ‖z‖ ≤ 1) :
    36 - 84*z + 126*z^2 - 126*z^3 + 84*z^4 - 36*z^5 + 9*z^6 - 1*z^7 ≠ 0 := by
  let A0 : ℂ := 36 - 84*z + 126*z^2 - 126*z^3 + 84*z^4 - 36*z^5 + 9*z^6 - 1*z^7
  let B0 : ℂ := -1 + 9*z - 36*z^2 + 84*z^3 - 126*z^4 + 126*z^5 - 84*z^6 + 36*z^7
  let A1 : ℂ := 1295 - 3015*z + 4500*z^2 - 4452*z^3 + 2898*z^4 - 1170*z^5 + 240*z^6
  let B1 : ℂ := 240 - 1170*z + 2898*z^2 - 4452*z^3 + 4500*z^4 - 3015*z^5 + 1295*z^6
  let A2 : ℂ := 323885 - 724725*z + 1026396*z^2 - 939372*z^3 + 534582*z^4 - 158310*z^5
  let B2 : ℂ := -158310 + 534582*z - 939372*z^2 + 1026396*z^3 - 724725*z^4 + 323885*z^5
  let A3 : ℂ := 61652075 - 115905699*z + 141870492*z^2 - 109466988*z^3 + 45105696*z^4
  let B3 : ℂ := 45105696 - 109466988*z + 141870492*z^2 - 115905699*z^3 + 61652075*z^4
  let A4 : ℂ := 27269780017 - 34089911001*z + 36238833684*z^2 - 23478390948*z^3
  let B4 : ℂ := -23478390948 + 36238833684*z - 34089911001*z^2 + 27269780017*z^3
  let A5 : ℂ := 15604183692799 - 6390285246999*z + 15234585759792*z^2
  let B5 : ℂ := 15234585759792 - 6390285246999*z + 15604183692799*z^2
  let A6 : ℂ := 572179703 - 118564767*z
  let B6 : ℂ := -118564767 + 572179703*z
  have h7 : Good 1 1 := ⟨one_ne_zero, le_rfl⟩
  have h6 : Good A6 B6 := by
    apply descend hz h7 (a:=572179703) (b:=-118564767) (g:=313332008551403920)
    · norm_num
    · norm_num
    all_goals dsimp only [A6,B6]; push_cast; ring
  have h5 : Good A5 B5 := by
    apply descend hz h6 (a:=15604183692799) (b:=15234585759792) (g:=19920219795278279)
    · norm_num
    · norm_num
    all_goals dsimp only [A5,B5,A6,B6]; push_cast; ring
  have h4 : Good A4 B4 := by
    apply descend hz h5 (a:=27269780017) (b:=-23478390948) (g:=12330415)
    · norm_num
    · norm_num
    all_goals dsimp only [A4,B4,A5,B5]; push_cast; ring
  have h3 : Good A3 B3 := by
    apply descend hz h4 (a:=61652075) (b:=45105696) (g:=64777)
    · norm_num
    · norm_num
    all_goals dsimp only [A3,B3,A4,B4]; push_cast; ring
  have h2 : Good A2 B2 := by
    apply descend hz h3 (a:=323885) (b:=-158310) (g:=1295)
    · norm_num
    · norm_num
    all_goals dsimp only [A2,B2,A3,B3]; push_cast; ring
  have h1 : Good A1 B1 := by
    apply descend hz h2 (a:=1295) (b:=240) (g:=5)
    · norm_num
    · norm_num
    all_goals dsimp only [A1,B1,A2,B2]; push_cast; ring
  have h0 : Good A0 B0 := by
    apply descend hz h1 (a:=36) (b:=-1) (g:=1)
    · norm_num
    · norm_num
    all_goals dsimp only [A0,B0,A1,B1]; push_cast; ring
  exact h0.1

theorem zero_free_nine {z : ℂ} (hz : ‖z‖ ≤ 1) : diag 7 z ≠ 0 := by
  by_cases h : z = 0
  · subst z; norm_num [diag_zero]
  intro e
  have ed := diag_identity 7 z
  rw [e,mul_zero] at ed
  norm_num at ed
  apply schur_nine hz
  apply mul_left_cancel₀ (pow_ne_zero 2 h)
  linear_combination -ed

#print axioms descend
#print axioms schur_nine
#print axioms zero_free_nine

end DualSmaleMeanValue
