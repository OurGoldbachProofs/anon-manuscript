import TwistCompatibility.Genus2.MumfordV6.Quadratic

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {t a b : ℚ_[p]} {x y : Ext t}

theorem close_root (hp : p ≠ 2) (ha : ‖a-1‖ < 1) :
    ∃ b : ℚ_[p], b^2 = a ∧ ‖b-1‖ < 1 ∧ b ≠ 0 := by
  obtain ⟨b,hb,h⟩ := Local.Edge.open_unit_square hp
    (x := 1) (y := 1-a) (by rw [norm_sub_rev,NormOneClass.norm_one]; exact ha)
  rw [sub_sub_cancel,one_mul] at h
  by_cases he : ‖b-1‖ < 1
  · exact ⟨b,h.symm,he,hb⟩
  have hh : ‖b+1‖ < 1 := by
    by_contra hn
    apply ha.not_ge
    rw [h,show b^2-1 = (b-1)*(b+1) by ring,norm_mul]
    exact one_le_mul_of_one_le_of_one_le (le_of_not_gt he) (le_of_not_gt hn)
  exact ⟨-b,by rw [neg_sq,h],by rw [show -b-1 = -(b+1) by ring,norm_neg]; exact hh,
    neg_ne_zero.mpr hb⟩

/-- Cancellation of the leading two terms of a quadratic norm would force
the radicand to be a square, including at the equal-depth boundary. -/
theorem norm_exact (hp : p ≠ 2) (h : ¬ IsSquare t) (x : Ext t) :
    ‖x.norm‖ = max (‖x.re‖^2) (‖t‖*‖x.im‖^2) := by
  rw [norm_formula,← norm_pow,← norm_pow,← norm_mul]
  refine le_antisymm (Elliptic.Odd.norm_sub_le _ _) (le_of_not_gt ?_)
  intro he
  have hl : ‖x.re^2-t*x.im^2‖ < ‖x.re^2‖ := by
    rcases lt_max_iff.mp he with hl|hl
    · exact hl
    rw [norm_sub_rev] at hl
    have hh := norm_dom hl
    rw [sub_sub_cancel] at hh
    rwa [norm_sub_rev,hh]
  have ht := norm_dom hl
  rw [sub_sub_cancel] at ht
  have hr := norm_pos_iff.mp ((norm_nonneg _).trans_lt hl)
  have hn : t*x.im^2 ≠ 0 := norm_ne_zero_iff.mp (ht.symm ▸ norm_ne_zero_iff.mpr hr)
  have hg := dominates hp hl
  rw [sub_sub_cancel,cl_mul (center h) (right_ne_zero_of_mul hn),
    cl_square (right_ne_zero_of_mul hn) (IsSquare.sq _),add_zero,cl_square hr (IsSquare.sq _)] at hg
  exact h ((square_iff hp (center h)).mpr hg)

theorem square_of_trace (x : Ext t) {w u : ℚ_[p]} (hw : w^2 = x.norm)
    (hu : u^2 = (x.re+w)/2) (hn : u ≠ 0) : IsSquare x := by
  rw [norm_formula] at hw
  refine ⟨⟨u,x.im/(2*u)⟩,?_⟩
  apply QuadraticAlgebra.ext
  · change x.re = u*u+t*(x.im/(2*u))*(x.im/(2*u))
    field_simp
    linear_combination -hw + (4*x.re-4*u^2-2*(x.re+w))*hu
  change x.im = u*(x.im/(2*u))+x.im/(2*u)*u+0*(x.im/(2*u))*(x.im/(2*u))
  field_simp
  ring

theorem close_one (hp : p ≠ 2) (h : ¬ IsSquare t) (hx : ‖(x-1).norm‖ < 1) :
    IsSquare x := by
  rw [norm_exact hp h,max_lt_iff] at hx
  change ‖x.re-1‖^2 < 1 ∧ ‖t‖*‖x.im-0‖^2 < 1 at hx
  rw [sub_zero,← one_pow (M := ℝ) 2, sq_lt_sq₀ (norm_nonneg _) zero_le_one] at hx
  have hr : ‖x.re‖ = 1 := by
    have hy := norm_dom (show ‖1-x.re‖ < ‖(1:ℚ_[p])‖ by rw [norm_sub_rev,NormOneClass.norm_one]; exact hx.1)
    rwa [sub_sub_cancel,NormOneClass.norm_one] at hy
  have ht : ‖x.re+1‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (by rw [hr,NormOneClass.norm_one,max_self])
  have hm : ‖x.norm-1‖ < 1 := by
    rw [norm_formula,sub_right_comm]
    refine (Elliptic.Odd.norm_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [show x.re^2-1 = (x.re-1)*(x.re+1) by ring,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans_lt hx.1
    rw [norm_mul,norm_pow]
    simpa using hx.2
  obtain ⟨w,hw,hh,_⟩ := close_root hp hm
  have he : ‖(x.re+w)/2-1‖ < 1 := by
    rw [show (x.re+w)/2-1 = ((x.re-1)+(w-1))/2 by ring,norm_div,Family.PadicH.two_norm hp,
      div_one]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt hx.1 hh)
  obtain ⟨u,hu,_,hn⟩ := close_root hp he
  exact square_of_trace x hw hu hn

theorem same_class (hp : p ≠ 2) (h : ¬ IsSquare t)
    (he : ‖(y-x).norm‖ < ‖x.norm‖) :
    (∃ w : Ext t, y = x*w^2) ∧ cl y.norm = cl x.norm := by
  have : Fact (¬ IsSquare t) := ⟨h⟩
  have hn := (norm_nonneg _).trans_lt he
  have hx : x ≠ 0 := by intro hx; simp [hx] at hn
  have hs : ‖(y/x-1).norm‖ < 1 := by
    apply lt_of_mul_lt_mul_right _ hn.le
    rw [one_mul,← norm_mul,← map_mul,sub_mul,div_mul_cancel₀ _ hx,one_mul]
    exact he
  obtain ⟨w,hw⟩ := close_one hp h hs
  have hy : y/x ≠ 0 := by intro h0; simp [h0] at hs
  have hm : w.norm ≠ 0 := by
    have hw' : w ≠ 0 := fun he => hy (by rw [hw,he,mul_zero])
    exact isUnit_iff_ne_zero.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp
      (isUnit_iff_ne_zero.mpr hw'))
  have ht : y = x*w^2 := by rw [pow_two,← hw,mul_div_cancel₀ _ hx]
  refine ⟨⟨w,ht⟩,?_⟩
  rw [ht,map_mul,map_pow,cl_mul (norm_pos_iff.mp hn) (pow_ne_zero _ hm),
    cl_square (pow_ne_zero _ hm) (IsSquare.sq _),add_zero]

theorem nearby (hp : p ≠ 2) (h : ¬ IsSquare t)
    (r : Fin 5 → ℚ_[p]) (e : ℚ_[p])
    (he : ‖(y-x).norm‖ < ‖t‖*‖x.im‖^2)
    (hs : IsSquare (aeval x (polynomial r e))) :
    IsSquare (aeval y (polynomial r e)) ∧ vector r y = vector r x := by
  have hf (i : Fin 5) :
      ‖((y-algebraMap ℚ_[p] _ (r i))-(x-algebraMap ℚ_[p] _ (r i))).norm‖ <
        ‖(x-algebraMap ℚ_[p] _ (r i)).norm‖ := by
    rw [sub_sub_sub_cancel_right,norm_exact hp h (x-algebraMap ℚ_[p] _ (r i))]
    refine he.trans_le (le_max_of_le_right ?_)
    change ‖t‖*‖x.im‖^2 ≤ ‖t‖*‖x.im-0‖^2
    rw [sub_zero]
  refine ⟨?_,funext fun i => (same_class hp h (hf i)).2⟩
  choose w hw using fun i => (same_class hp h (hf i)).1
  obtain ⟨u,hu⟩ := hs
  refine ⟨u*(∏ i, w i),?_⟩
  rw [mul_mul_mul_comm,← hu]
  simp only [polynomial,map_mul,map_prod,map_sub,aeval_C,aeval_X,hw,
    Finset.prod_mul_distrib,mul_assoc,pow_two]

end TwistCompatibility.Genus2.MumfordV6.Quadratic
