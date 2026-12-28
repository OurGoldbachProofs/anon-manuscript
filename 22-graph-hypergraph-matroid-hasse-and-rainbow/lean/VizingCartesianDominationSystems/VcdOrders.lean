import VizingCartesianDominationSystems.VcdPackBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem full_axis (hd : Dominates (G.boxProd H) D) :
    project D Finset.univ = Finset.univ ∨ project (flipSet D) Finset.univ = Finset.univ := by
  classical
  by_cases t : ∀ x, x ∈ project D Finset.univ
  · exact Or.inl (Finset.eq_univ_of_forall t)
  push Not at t
  obtain ⟨x,hx⟩ := t
  right
  apply Finset.eq_univ_of_forall
  intro y
  obtain ⟨⟨u,v⟩,hu,hn⟩ := hd (x,y)
  rcases (product_near _ _).mp hn with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact (projects _).mpr ⟨_,Finset.mem_univ _,flip_mem.mpr hu⟩
  · exact (hx ((projects _).mpr ⟨_,Finset.mem_univ _,hu⟩)).elim

theorem min_order (G : SimpleGraph V) (H : SimpleGraph W) :
    min (Fintype.card V) (Fintype.card W) ≤ gamma (G.boxProd H) := by
  obtain ⟨S,he,hs⟩ := minimumSet (G.boxProd H)
  rcases full_axis hs with e|e
  · have h := project_size S Finset.univ
    rw [e,Finset.card_univ,mass_all,he] at h
    exact (min_le_left _ _).trans h
  · have h := project_size (flipSet S) Finset.univ
    rw [e,Finset.card_univ,mass_all,flip_card,he] at h
    exact (min_le_right _ _).trans h

theorem large_orders (hv : gamma G * gamma H ≤ Fintype.card V)
    (hw : gamma G * gamma H ≤ Fintype.card W) : Sharp G H :=
  (le_min hv hw).trans (min_order G H)

end VizingCartesianDominationSystems
