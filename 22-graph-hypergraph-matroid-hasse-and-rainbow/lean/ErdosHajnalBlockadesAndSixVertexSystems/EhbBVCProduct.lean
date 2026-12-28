import ErdosHajnalBlockadesAndSixVertexSystems.EhbBVCLayers
import ErdosHajnalBlockadesAndSixVertexSystems.EhbACograph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Delete one bipartite component and concatenate corresponding color classes. -/
theorem vc_one_two_color (hd : (traces G).vcDim ≤ 1)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) (S : Finset V) :
    ∃ A B : Finset V, A ∪ B = S ∧ Gᶜ.IsClique A ∧ Gᶜ.IsClique B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|hs
    · exact ⟨∅,∅,by simp [e, SimpleGraph.IsClique]⟩
    obtain ⟨A,ha,B,hb,⟨x,hx⟩,ca,cb,cross⟩ := vc_one_layers hd ht hs
    have hr : S \ (A ∪ B) ⊂ S := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
      ⟨x,ha hx,fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)⟩
    obtain ⟨C,D,e,cc,cd⟩ := ih _ hr
    refine ⟨A ∪ C,B ∪ D,?_,?_,?_⟩
    · rw [show (A ∪ C) ∪ (B ∪ D) = (C ∪ D) ∪ (A ∪ B) by ac_rfl,e,
        Finset.sdiff_union_of_subset (Finset.union_subset ha hb)]
    · apply fullCross_union _ ca cc
      intro a h c k
      exact cross a (Finset.mem_union_left _ h) c (by rw [← e]; exact Finset.mem_union_left _ k)
    · apply fullCross_union _ cb cd
      intro b h d k
      exact cross b (Finset.mem_union_right _ h) d (by rw [← e]; exact Finset.mem_union_right _ k)

/-- With neighborhood VC dimension at most one the graph is either a cograph
or bipartite. In either case the exact product bound holds. -/
theorem vc_one_product (hd : (traces G).vcDim ≤ 1) :
    Fintype.card V ≤ G.cliqueNum * G.indepNum := by
  by_cases h : ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
  · obtain ⟨_,_,_,a,b,c⟩ := h
    rw [← Nat.card_eq_fintype_card]
    exact cograph_product (vc_one_triangle_cograph hd a b c)
  push Not at h
  obtain ⟨A,B,e,ha,hb⟩ := vc_one_two_color hd h Finset.univ
  rw [← SimpleGraph.cliqueNum_compl]
  by_cases edge : ∃ x y, G.Adj x y
  · obtain ⟨x,y,hxy⟩ := edge
    have hc : G.IsClique ({x,y} : Finset V) := by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => hxy
    have ct := hc.card_le_cliqueNum
    rw [Finset.card_pair hxy.ne] at ct
    have h' := Finset.card_union_le A B
    rw [e,Finset.card_univ] at h'
    exact h'.trans ((Nat.add_le_add ha.card_le_cliqueNum hb.card_le_cliqueNum).trans
      (by rw [← two_mul]; exact Nat.mul_le_mul_right _ ct))
  have hf : InducedFree (SimpleGraph.pathGraph 4) G := by
    rintro ⟨f⟩
    exact edge ⟨f 0,f 1,f.map_rel_iff.mpr (by decide)⟩
  rw [SimpleGraph.cliqueNum_compl, ← Nat.card_eq_fintype_card]
  exact cograph_product hf

theorem vc_one_half (hd : (traces G).vcDim ≤ 1) :
    ∃ A : Finset V, Homogeneous G A ∧ (Fintype.card V : ℝ) ^ ((1:ℝ)/2) ≤ A.card := by
  obtain ⟨A,ha,ca⟩ := homNum_attained G
  have hp : Fintype.card V ≤ homNum G ^ 2 := by
    rw [homNum_eq,sq]
    exact (vc_one_product hd).trans (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
  refine ⟨A,ha,?_⟩
  rw [ca,one_div]
  simpa only [Nat.cast_ofNat] using (reciprocal_iff_order (by decide : 0 < 2)).mpr hp

end Ehb
