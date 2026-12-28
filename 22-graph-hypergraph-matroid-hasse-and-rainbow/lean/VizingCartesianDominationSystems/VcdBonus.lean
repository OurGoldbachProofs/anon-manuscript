import VizingCartesianDominationSystems.VcdReplace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

noncomputable def credit (H : SimpleGraph W) (D : Finset (V × W)) (P : Finset W) (x : V) :=
  (select P fun y => y ∉ row D x ∧ Covers H (ball H y) (row D x)).card

theorem replace_global {P Q : Finset W} {f : W → W}
    (hd : Dominates (G.boxProd H) D) (ha : Assignment H (missed H P) Q f) (x : V) :
    gamma H + credit H D P x + missingCount (missed H P) Q G D f x ≤
      P.card + Q.card + (outside (row D x) P).card := by
  classical
  let T := row D x
  let C := select P fun y => y ∉ T ∧ Covers H (ball H y) T
  let B := remain (missed H P) Q G D f x
  let M := (P \ C) ∪ outside T P
  have ts : T ⊆ M := by
    intro y hy
    by_cases hp : y ∈ P
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨hp,fun h => (selected.mp h).2.1 hy⟩)
    · exact Finset.mem_union_right _ (selected.mpr ⟨hy,hp⟩)
  have hc : Dominates H (M ∪ B) := by
    intro y
    by_cases hy : Hits H P y
    · obtain ⟨z,hz,he⟩ := hy
      apply enlarge H (Finset.subset_union_left (s₁ := M))
      by_cases h : z ∈ C
      · exact enlarge H ts ((selected.mp h).2.2 y ((in_ball H).mpr (turn H he)))
      · exact ⟨z,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩),he⟩
    · rcases replace_cover hd ha x ((in_missed H).mpr hy) with ht|hb
      · exact enlarge H (Finset.Subset.trans Finset.subset_union_right
          (Finset.subset_union_left (s₁ := M))) ht
      · exact enlarge H Finset.subset_union_right hb
  have hh := (gamma_le H hc).trans (Finset.card_union_le M B)
  have hm : M.card ≤ (P \ C).card + (outside T P).card := Finset.card_union_le _ _
  have he : (P \ C).card + C.card = P.card :=
    Finset.card_sdiff_add_card_eq_card (sub_select _ _)
  have ht : missingCount (missed H P) Q G D f x + B.card = Q.card := remain_card _ _ _ _ _ _
  change gamma H + C.card + _ ≤ P.card + Q.card + (outside T P).card
  omega

end VizingCartesianDominationSystems
