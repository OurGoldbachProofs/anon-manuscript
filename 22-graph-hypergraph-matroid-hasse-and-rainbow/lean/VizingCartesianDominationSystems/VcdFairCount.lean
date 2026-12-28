import VizingCartesianDominationSystems.VcdReception

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} {G : SimpleGraph V} {S Q : Finset V} {f : V → V}

theorem count_cells (ha : Assignment G S Q f) (hq : Q.card = cost G S)
    {U B : Finset V} (hu : U ⊆ Q) (hb : ∀ z ∈ U, Covers G (cell S f z) B) :
    U.card ≤ B.card := by
  classical
  have hv : Covers G S (B ∪ (Q \ U)) := by
    intro x hx
    by_cases h : f x ∈ U
    · exact enlarge G Finset.subset_union_left (hb _ h x (selected.mpr ⟨hx,rfl⟩))
    · exact ⟨_,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(ha x hx).1,h⟩),(ha x hx).2⟩
  have hi := (cost_le G hv).trans (Finset.card_union_le _ _)
  have := Finset.card_sdiff_add_card_eq_card hu
  omega

theorem independent_fair (hi : Free G S) (ha : Assignment G S Q f)
    (hq : Q.card = cost G S) : Fair G S Q f := by
  classical
  intro D
  let U := select Q (Satisfied G S f D)
  let A := select D (· ∈ S)
  let B := outside D S
  let T := select U (· ∈ A.image f)
  let L := outside U (A.image f)
  have ht : T.card ≤ A.card :=
    (Finset.card_le_card (t := A.image f) (fun _ hx => (selected.mp hx).2)).trans Finset.card_image_le
  have hl : L.card ≤ B.card := by
    refine count_cells ha hq (fun _ hz => (selected.mp (selected.mp hz).1).1) ?_
    intro z hz x hx
    obtain ⟨hu,hn⟩ := selected.mp hz
    have hc : Covers G (cell S f z) D := by
      refine (selected.mp hu).2.resolve_left ?_
      rintro ⟨y,hy,hf⟩
      obtain ⟨hs,he⟩ := selected.mp hf
      exact hn (Finset.mem_image.mpr ⟨y,selected.mpr ⟨hy,hs⟩,he⟩)
    obtain ⟨y,hy,he⟩ := hc x hx
    refine ⟨y,selected.mpr ⟨hy,?_⟩,he⟩
    intro hs
    have hxy := hi _ (selected.mp hx).1 _ hs he
    exact hn (Finset.mem_image.mpr ⟨y,selected.mpr ⟨hy,hs⟩,hxy ▸ (selected.mp hx).2⟩)
  have i : T.card + L.card = U.card := split_card _ _
  have j : A.card + B.card = D.card := split_card _ _
  change U.card ≤ D.card
  omega

end VizingCartesianDominationSystems
