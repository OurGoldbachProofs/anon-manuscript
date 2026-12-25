import AlgebraicLifting.Intersection.PickArea

/-! # Vertical sections of the interior -/

noncomputable section
namespace AlgebraicLifting.Intersection.Pick
open MeasureTheory Set

variable {V : Finset (ℤ × ℤ)} {P : Set (ℝ × ℝ)} {a b x y : ℝ}

theorem proj_interior (hp : Prod.fst '' P = Icc a b) (h : (x,y) ∈ interior P) :
    x ∈ Ioo a b := by
  have e := isOpenMap_fst.image_interior_subset P (mem_image_of_mem _ h)
  rwa [hp,interior_Icc] at e

theorem proj_interior_surj (hc : Convex ℝ P) (hn : (interior P).Nonempty)
    (hp : Prod.fst '' P = Icc a b) (hx : x ∈ Ioo a b) : ∃ y, (x,y) ∈ interior P := by
  obtain ⟨⟨u,v⟩,hu⟩ := hn
  have aux (w : ℝ) (hw : w ∈ Icc a b) (h : x ∈ openSegment ℝ u w) :
      ∃ y, (x,y) ∈ interior P := by
    obtain ⟨⟨w,t⟩,ht,rfl⟩ := hp.ge hw
    obtain ⟨s,r,hs,hr,hsr,rfl⟩ := h
    exact ⟨s*v+r*t,hc.openSegment_interior_self_subset_interior hu ht
      ⟨s,r,hs,hr,hsr,rfl⟩⟩
  rcases lt_trichotomy x u with h|h|h
  · apply aux a (left_mem_Icc.mpr (hx.1.trans hx.2).le)
    rw [openSegment_symm, openSegment_eq_Ioo (hx.1.trans h)]
    exact ⟨hx.1,h⟩
  · exact ⟨v,h.symm ▸ hu⟩
  · apply aux b (right_mem_Icc.mpr (hx.1.trans hx.2).le)
    rw [openSegment_eq_Ioo (h.trans hx.2)]
    exact ⟨h,hx.2⟩

theorem interior_fiber (hk : IsCompact P) (hc : Convex ℝ P) (hn : (interior P).Nonempty)
    (hp : Prod.fst '' P = Icc a b) (hx : x ∈ Ioo a b) :
    {y | (x,y) ∈ interior P} = Ioo (-upper (mirror '' P) x) (upper P x) := by
  have hx' := hp.ge (Ioo_subset_Icc_self hx)
  obtain ⟨v,hv⟩ := proj_interior_surj hc hn hp hx
  have aux (w : ℝ) (hw : (x,w) ∈ P) : openSegment ℝ v w ⊆ {y | (x,y) ∈ interior P} := by
    rintro _ ⟨s,r,hs,hr,hsr,rfl⟩
    refine hc.openSegment_interior_self_subset_interior hv hw ⟨s,r,hs,hr,hsr,?_⟩
    exact Prod.ext (show s*x+r*x = x by rw [← add_mul, hsr, one_mul]) rfl
  ext t
  constructor
  · intro ht
    have hh : t ∈ interior {y | (x,y) ∈ P} := by
      have h : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
      exact mem_interior_iff_mem_nhds.mpr (h.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp ht))
    rwa [fiber_eq hk hc hx', interior_Icc] at hh
  · intro ht
    rcases lt_trichotomy t v with h|h|h
    · apply aux _ (lower_mem hk hx')
      rw [openSegment_symm, openSegment_eq_Ioo (ht.1.trans h)]
      exact ⟨ht.1,h⟩
    · exact h.symm ▸ hv
    · apply aux _ (upper_mem hk hx')
      rw [openSegment_eq_Ioo (h.trans ht.2)]
      exact ⟨h,ht.2⟩

theorem width_pos (hk : IsCompact P) (hc : Convex ℝ P) (hn : (interior P).Nonempty)
    (hp : Prod.fst '' P = Icc a b) (hx : x ∈ Ioo a b) :
    -upper (mirror '' P) x < upper P x := by
  obtain ⟨y,hy⟩ := proj_interior_surj hc hn hp hx
  exact nonempty_Ioo.mp ((interior_fiber hk hc hn hp hx) ▸
    (show {y | (x,y) ∈ interior P}.Nonempty from ⟨y,hy⟩))

end AlgebraicLifting.Intersection.Pick
