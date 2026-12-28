import ErdosHajnalBlockadesAndSixVertexSystems.EhbBTraceBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

variable [DecidableEq V] {G : SimpleGraph V}

/-- A repeated trace on a disjoint shore gives a pure pair against at least
half of that shore. -/
theorem repeat_to_cross {A B R : Finset V} (hd : Disjoint A B)
    (hr : R ⊆ B) (h : ∀ x ∈ A, rowIn G x B = R) :
    ∃ Y ⊆ B, B.card ≤ 2*Y.card ∧ (FullCross G A Y ∨ FullCross Gᶜ A Y) := by
  by_cases large : B.card ≤ 2*R.card
  · refine ⟨R,hr,large,Or.inl ?_⟩
    intro x hx y hy
    rw [← h x hx] at hy
    exact (rowIn_spec.mp hy).2
  have hsize := Finset.card_sdiff_add_card_eq_card hr
  refine ⟨B \ R,Finset.sdiff_subset,by omega,Or.inr ?_⟩
  intro x hx y hy
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hy
  rw [SimpleGraph.compl_adj]
  refine ⟨fun e => Finset.disjoint_left.mp hd hx (e.symm ▸ hb),?_⟩
  rw [← h x hx] at hn
  exact fun e => hn (rowIn_spec.mpr ⟨hb,e⟩)

variable [Fintype V]

theorem vc_cross {A B : Finset V} {q d : ℕ} (hd : (traces G).vcDim ≤ d)
    (ha : 0 < A.card) (hdis : Disjoint A B)
    (hn : (∑ i ∈ Finset.range (d+1), B.card.choose i)*q ≤ A.card) :
    ∃ X ⊆ A, ∃ Y ⊆ B, q ≤ X.card ∧ B.card ≤ 2*Y.card ∧
      (FullCross G X Y ∨ FullCross Gᶜ X Y) := by
  have h := (Nat.mul_le_mul_right q (rowPatterns_sauer A B hd)).trans hn
  obtain ⟨X,hx,cx,R,hr,e⟩ := rowPatterns_repeat ha h
  obtain ⟨Y,hy,cy,c⟩ := repeat_to_cross (Disjoint.mono_left hx hdis) hr e
  exact ⟨X,hx,Y,hy,cx,cy,c⟩

/-- A power-size pure pair in every subset. Only the original graph's
neighborhood VC dimension is assumed bounded. -/
theorem vc_pure_pair {S : Finset V} {q d : ℕ} (hd : (traces G).vcDim ≤ d)
    (hq : 0 < q) (hn : 2*q + (d+1)*(2*q)^d*q ≤ S.card) :
    ∃ X ⊆ S, ∃ Y ⊆ S, q ≤ X.card ∧ q ≤ Y.card ∧
      (FullCross G X Y ∨ FullCross Gᶜ X Y) := by
  obtain ⟨B,hb,cb⟩ := Finset.exists_subset_card_eq (by omega : 2*q ≤ S.card)
  let A := S \ B
  have ca : A.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hb
  have hpos : 0 < (d+1)*(2*q)^d*q := by positivity
  have h := rowPatterns_polynomial (G := G) A (B := B) hd (by omega)
  rw [cb] at h
  obtain ⟨X,hx,cx,R,hr,e⟩ := rowPatterns_repeat (A := A) (by omega)
    ((Nat.mul_le_mul_right q h).trans (by omega))
  have dis : Disjoint A B :=
    Finset.disjoint_left.mpr (fun _ ht => (Finset.mem_sdiff.mp ht).2)
  obtain ⟨Y,hy,cy,c⟩ := repeat_to_cross (Disjoint.mono_left hx dis) hr e
  exact ⟨X,hx.trans Finset.sdiff_subset,Y,hy.trans hb,cx,by omega,c⟩

end Ehb
