import TuzaTriangleTransversal.TttDuality
import TuzaTriangleTransversal.TttCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {E : Type} [DecidableEq E] {F : Family E} {g : E → ℝ}

theorem drop_cost (e : E) (he : e ∈ supp F) (hg : ∀ x ∈ supp F, 0 ≤ g x) :
    (∑ x ∈ supp (rest F {e}), g x) + g e ≤ ∑ x ∈ supp F, g x := by
  have hn : e ∉ supp (rest F {e}) := by
    intro h
    exact Finset.disjoint_left.mp (rest_disj (F := F) (C := {e}) (Finset.Subset.refl _))
      (Finset.mem_singleton_self _) h
  rw [add_comm,← Finset.sum_insert hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset he (supp_mono (rest_sub ..))) (fun x hx _ => hg x hx)

omit [DecidableEq E] in
theorem shift_cost (S : Finset E) (g : E → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (h : 3 * m < 1) (hc : 3 * (∑ e ∈ S, g e) ≤ S.card) :
    ∑ e ∈ S, (g e - m) / (1 - 3 * m) ≤ ∑ e ∈ S, g e := by
  simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1 - 3 * m)]
  nlinarith [mul_le_mul_of_nonneg_right hc hm]

variable {V : Type} [DecidableEq V] {H : Family (Edge V)}

theorem zero_forces_large (hf : Triangles H) (w : Edge V → ℝ)
    (hw : ∀ t ∈ H, 1 ≤ ∑ e ∈ t, w e) (x : Edge V) (hx : x ∈ supp H) (he : w x = 0) :
    ∃ y ∈ supp H, 1 ≤ 2 * w y := by
  obtain ⟨t,ht,hxt⟩ := mem_supp.mp hx
  have hc := Finset.card_erase_of_mem hxt
  rw [(hf t ht).size] at hc
  obtain ⟨a,b,hn,hab⟩ := Finset.card_eq_two.mp hc
  have hs := hw t ht
  rw [← Finset.add_sum_erase _ w hxt,he,hab,Finset.sum_pair hn] at hs
  have hs' := (Finset.erase_subset x t).trans (part_supp ht)
  rw [hab] at hs'
  by_cases h : 1 ≤ 2 * w a
  · exact ⟨a,hs' (by simp),h⟩
  · exact ⟨b,hs' (by simp),by linarith⟩

variable [Fintype V]

theorem round_support (hf : Triangles H) (w : Edge V → ℝ)
    (hw : ∀ e ∈ supp H, 0 ≤ w e) (hc : ∀ t ∈ H, 1 ≤ ∑ e ∈ t, w e) :
    (tau H : ℝ) ≤ 2 * ∑ e ∈ supp H, w e := by
  induction H using Finset.strongInductionOn generalizing w with
  | _ H ih =>
    by_cases hsum : (↑(supp H).card : ℝ) ≤ 4 * ∑ e ∈ supp H, w e
    · have hbound : 2 * (tau H : ℝ) ≤ (supp H).card := by
        exact_mod_cast cut hf _ (Finset.Subset.refl _)
      linarith
    have hpos : 0 ≤ ∑ e ∈ supp H, w e := Finset.sum_nonneg hw
    have hn : (supp H).Nonempty := Finset.card_pos.mp (by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at hsum
      linarith)
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image _ w hn
    let m := w x
    have hm : 0 ≤ m := hw x hx
    have low : ((supp H).card : ℝ) * m ≤ ∑ e ∈ supp H, w e := by
      simpa using (Finset.sum_le_sum hmin)
    have hd : 3 * m < 1 := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (supp H).card)]
    have hp : 0 < 1 - 3 * m := by linarith
    let u := fun e => (w e - m) / (1 - 3 * m)
    have hu : ∀ e ∈ supp H, 0 ≤ u e :=
      fun e he => div_nonneg (sub_nonneg.mpr (hmin e he)) hp.le
    have hv : ∀ t ∈ H, 1 ≤ ∑ e ∈ t, u e := by
      intro t ht
      simp only [u,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,
        Finset.sum_const,nsmul_eq_mul,(hf t ht).size]
      rw [← div_eq_mul_inv,le_div_iff₀ hp]
      push_cast
      linarith [hc t ht]
    obtain ⟨y,hy,high⟩ := zero_forces_large hf u hv x hx (by simp [u,m])
    have hr : rest H {y} ⊂ H := by
      obtain ⟨t,ht,hyt⟩ := mem_supp.mp hy
      refine (Finset.ssubset_iff_of_subset (rest_sub ..)).mpr ⟨t,ht,fun h => ?_⟩
      exact Finset.disjoint_left.mp (mem_rest.mp h).2 hyt (Finset.mem_singleton_self _)
    have hi := ih _ hr (hf.sub hr.1) u (fun e he => hu e (supp_mono hr.1 he))
      (fun t ht => hv t (hr.1 ht))
    have hcut : (tau H : ℝ) ≤ 1 + tau (rest H {y}) := by
      exact_mod_cast (by simpa using cut_le hf.proper {y} :
        tau H ≤ 1 + tau (rest H {y}))
    have hcost := drop_cost y hy hu
    have hu' : ∑ e ∈ supp H, u e ≤ ∑ e ∈ supp H, w e :=
      shift_cost _ _ _ hm hd (by linarith)
    linarith

theorem krivelevich_cover (hf : Triangles H) : (tau H : ℝ) ≤ 2 * nuStar H := by
  rw [strong_duality hf.proper,← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  apply le_csInf (cover_values_ne hf.proper)
  rintro _ ⟨w,hw,rfl⟩
  have h := round_support hf w (fun e _ => hw.1 e) hw.2
  have hi := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (supp H))
    (f := w) (fun e _ _ => hw.1 e)
  linarith

end TuzaTriangleTransversal
