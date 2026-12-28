import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPuncture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {s : Set V}

theorem induced_compl (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext x y
  simp [Subtype.ext_iff]

theorem order_parts [Finite V] (s : Set V) :
    Nat.card s + Nat.card (sᶜ : Set V) = Nat.card V := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.Set.sumCompl s)

theorem part_smaller [Finite V] (ht : sᶜ.Nonempty) :
    Nat.card s < Nat.card V := by
  have hp : 0 < Nat.card (sᶜ : Set V) := Nat.card_pos_iff.mpr ⟨ht.to_subtype, inferInstance⟩
  rw [← order_parts s]
  omega

theorem induced_max_clique (G : SimpleGraph V) (s : Set V) :
    ∃ t : Finset V, G.IsClique t ∧ (t : Set V) ⊆ s ∧
      t.card = (G.induce s).cliqueNum := by
  obtain ⟨u, hu⟩ := (G.induce s).exists_isNClique_cliqueNum
  have hc := clique_map (SimpleGraph.Embedding.induce s) hu.isClique
  refine ⟨_, hc, ?_, by rw [Finset.card_map, hu.card_eq]⟩
  intro x hx
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
  exact z.property

/-- In an anticomplete cut maximum independent sets can be combined. -/
theorem antiCut_add [Finite V] (h : AntiCut G s) :
    (Gᶜ.induce s).cliqueNum + (Gᶜ.induce sᶜ).cliqueNum ≤ Gᶜ.cliqueNum := by
  classical
  obtain ⟨a, ha, hsa, hca⟩ := induced_max_clique Gᶜ s
  obtain ⟨b, hb, hsb, hcb⟩ := induced_max_clique Gᶜ sᶜ
  have hd : Disjoint a b := Finset.disjoint_left.mpr (fun _ hx hy => hsb hy (hsa hx))
  have hc : Gᶜ.IsClique (a ∪ b : Finset V) := by
    rw [Finset.coe_union]
    rw [SimpleGraph.IsClique, Set.pairwise_union]
    refine ⟨ha, hb, fun x hx y hy he => ?_⟩
    have hn := (G.compl_adj _ _).mpr ⟨he, h.2.2 x (hsa hx) y (hsb hy)⟩
    exact ⟨hn, hn.symm⟩
  rw [← hca, ← hcb, ← Finset.card_union_of_disjoint hd]
  exact hc.card_le_cliqueNum

def CliqueProduct (G : SimpleGraph V) : Prop :=
  Nat.card V ≤ G.cliqueNum * Gᶜ.cliqueNum

theorem cliqueProduct_compl (G : SimpleGraph V) : CliqueProduct Gᶜ ↔ CliqueProduct G := by
  rw [CliqueProduct, compl_compl, mul_comm, CliqueProduct]

theorem antiCut_product [Finite V] (h : AntiCut G s)
    (ha : CliqueProduct (G.induce s)) (hb : CliqueProduct (G.induce sᶜ)) :
    CliqueProduct G := by
  unfold CliqueProduct at *
  rw [induced_compl] at ha hb
  rw [← order_parts s]
  exact le_trans (Nat.add_le_add ha hb) <| calc
    _ ≤ G.cliqueNum * (Gᶜ.induce s).cliqueNum + G.cliqueNum * (Gᶜ.induce sᶜ).cliqueNum :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (SimpleGraph.cliqueNum_induce_le s))
        (Nat.mul_le_mul_right _ (SimpleGraph.cliqueNum_induce_le sᶜ))
    _ ≤ _ := by rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left _ (antiCut_add h)

end Ehb
