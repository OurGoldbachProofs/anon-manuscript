import AlgebraicLifting.StapledonAll.Columns

/-! In minimum width at least two, a vertical side must attain the full
width. The column next to that side forces width two. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll

open HStarV7 Intersection Intersection.Edge Intersection.Pick MeasureTheory
open scoped Pointwise

namespace Strip

variable {S : Set (ℝ × ℝ)} {p l : ℝ} (D : Strip S p l)
include D

theorem wedge {x y : ℝ} (hx : 1 ≤ x) (hy : (x,y) ∈ S) :
    0 ≤ y ∧ y + (x-1)*l ≤ x ∧ y ≤ x := by
  have hx' : 0 < x := by linarith
  have aux {z : ℝ} (hz : (0,z) ∈ S) : 0 ≤ (1-x⁻¹)*z+x⁻¹*y ∧ (1-x⁻¹)*z+x⁻¹*y ≤ 1 := by
    have h := fiber_mix D.convex hz hy (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx))
      (inv_nonneg.mpr hx'.le) (sub_add_cancel _ _)
    rw [mul_zero,zero_add,inv_mul_cancel₀ hx'.ne'] at h
    exact D.first _ h
  have h := aux D.left
  have h' := (aux D.top).2
  rw [mul_zero,zero_add] at h
  rw [sub_mul,one_mul,sub_add_eq_add_sub,add_sub_assoc,← mul_sub,← div_eq_inv_mul] at h'
  rw [← div_eq_inv_mul] at h
  refine ⟨(le_div_iff₀ hx').mp (by simpa using h.1) |>.trans' (by simp),?_,
    by simpa using (div_le_iff₀ hx').mp h.2⟩
  linarith only [(div_le_iff₀ hx').mp (show (y-l)/x ≤ 1-l by linarith)]

theorem grid_cases {i j : ℤ} (h : ((i:ℝ),(j:ℝ)) ∈ S) :
    ((i:ℝ) = 0 ∧ 0 ≤ (j:ℝ) ∧ (j:ℝ) ≤ l) ∨
    (1 ≤ (i:ℝ) ∧ 0 ≤ (j:ℝ) ∧ (j:ℝ)+((i:ℝ)-1)*l ≤ i ∧ (j:ℝ) ≤ i) := by
  rcases (show 0 ≤ i by exact_mod_cast (D.rangeX _ _ h).1).eq_or_lt with h'|h'
  · subst i
    rw [Int.cast_zero] at h ⊢
    exact Or.inl ⟨rfl,D.rangeY _ h⟩
  have h1 : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
  exact Or.inr ⟨h1,D.wedge h1 h⟩

theorem first_extreme (hl : l < p) : (p,p) ∈ S := by
  by_contra h
  have lo : S ⊆ {z | 0 ≤ z.2} := by
    apply D.hull _ (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear _)
    exact fun _ _ ht => (D.grid_cases ht).elim (fun e => e.2.1) (fun e => e.2.1)
  have up : S ⊆ {z | z.2 < p} := by
    apply D.hull _ (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear _)
    intro i j ht
    rcases D.grid_cases ht with e|e
    · exact e.2.2.trans_lt hl
    have hs := (D.rangeX _ _ ht).2
    exact (e.2.2.2.trans hs).lt_of_ne fun he => h (by
      have hi : (i:ℝ) = p := by linarith [e.2.2.2]
      rw [hi,he] at ht
      exact ht)
  obtain ⟨x,y,z,w,hy,hw,he⟩ := D.narrow 0
  rw [Int.cast_zero] at he
  linarith only [he,show y < p from up hy,show 0 ≤ w from lo hw]

theorem other_extreme (hl : l = 0) : (p,0) ∈ S := by
  by_contra h
  let L := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  have up : S ⊆ {z | L z ≤ 0} := by
    apply D.hull _ (convex_halfSpace_le L.isLinear _)
    intro i j ht
    change (j:ℝ)-i ≤ 0
    rcases D.grid_cases ht with e|e
    · linarith
    exact sub_nonpos.mpr e.2.2.2
  have lo : S ⊆ {z | -p < L z} := by
    apply D.hull _ (convex_halfSpace_gt L.isLinear _)
    intro i j ht
    change -p < (j:ℝ)-i
    have hb : 0 ≤ (j:ℝ) :=
      (D.grid_cases ht).elim (fun e => e.2.1) (fun e => e.2.1)
    have hs := (D.rangeX _ _ ht).2
    by_contra! hn
    exact h (by rw [←show (i:ℝ) = p by linarith,←show (j:ℝ) = 0 by linarith]; exact ht)
  obtain ⟨x,y,z,w,hy,hw,he⟩ := D.narrow 1
  rw [Int.cast_one] at he
  linarith only [he,show y-x ≤ 0 from up hy,show -p < w-z from lo hw]

theorem alternatives (hp : 2 ≤ p) :
    p = 2 ∧ ((l = 2 ∧ (2,0) ∈ S) ∨ (l = 0 ∧ (2,0) ∈ S ∧ (2,2) ∈ S)) := by
  rcases le_or_gt p l with hl|hl
  · obtain ⟨y,hy⟩ := D.right
    obtain ⟨hy₀,h,_⟩ := D.wedge (by linarith) hy
    have ht : p = 2 := by nlinarith
    have ht' : l = 2 := by nlinarith
    exact ⟨ht,Or.inl ⟨ht',by rw [←ht,←show y = 0 by nlinarith]; exact hy⟩⟩
  have h := D.first_extreme hl
  have ht := (D.wedge (by linarith) h).2.1
  have hz : l = 0 := by nlinarith [(D.rangeY _ D.top).1]
  have h' := D.other_extreme hz
  have hp' : 0 < p := by linarith
  obtain ⟨c,hc⟩ := D.last
  have aux {y : ℝ} (hy : (p,y) ∈ S) : c ≤ (p-1)/p*y ∧ (p-1)/p*y ≤ c+1 := by
    have h₁ : 0 ≤ (p-1)/p := div_nonneg (by linarith) hp'.le
    have h₂ : (p-1)/p ≤ 1 := (div_le_iff₀ hp').mpr (by linarith)
    have hm := fiber_mix D.convex D.left hy (sub_nonneg.mpr h₂) h₁ (sub_add_cancel _ _)
    rw [mul_zero,zero_add,div_mul_cancel₀ _ hp'.ne',zero_add] at hm
    exact hc _ hm
  have hu := aux h
  have hv := aux h'
  rw [div_mul_cancel₀ _ hp'.ne'] at hu
  have he : p = 2 := by linarith
  exact ⟨he,Or.inr ⟨hz,by rw [←he]; exact h',by rw [←he]; exact h⟩⟩

end Strip
end AlgebraicLifting.StapledonAll
