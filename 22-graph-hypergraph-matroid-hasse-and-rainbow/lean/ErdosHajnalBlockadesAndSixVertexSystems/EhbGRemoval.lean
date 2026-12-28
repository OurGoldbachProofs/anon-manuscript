import ErdosHajnalBlockadesAndSixVertexSystems.EhbGStrip

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type}

/-- The independent sets selected at distinct steps concatenate. The charge
for each step is measured in the clique number of the original host. -/
theorem stable_removals {G : SimpleGraph V} {X : Finset V} {R : ℝ}
    (step : ∀ Y ⊆ X, Y.Nonempty → ∃ C ⊆ Y, Gᶜ.IsClique C ∧
      ∃ T ⊂ Y, FullCross Gᶜ C T ∧
      (Y.card : ℝ) ≤ T.card + R * ((G.cliqueNum : ℝ)*C.card))
    {Y : Finset V} (hy : Y ⊆ X) :
    ∃ I ⊆ Y, Gᶜ.IsClique I ∧ (Y.card : ℝ) ≤ R * ((G.cliqueNum : ℝ)*I.card) := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with e|hne
    · exact ⟨∅,Finset.empty_subset _,by simp [e,SimpleGraph.IsClique]⟩
    obtain ⟨C,hc,hC,T,ht,cross,pay⟩ := step Y hy hne
    obtain ⟨I,hi,hI,hb⟩ := ih T ht (ht.1.trans hy)
    have dis : FullCross Gᶜ C I := fun _ h₁ _ h₂ => cross _ h₁ _ (hi h₂)
    refine ⟨C ∪ I,Finset.union_subset hc (hi.trans ht.1),fullCross_union dis hC hI,?_⟩
    rw [Finset.card_union_of_disjoint (fullCross_disjoint dis),Nat.cast_add,mul_add,mul_add,add_comm]
    exact pay.trans (add_le_add_left hb _)

/-- Nonzero degree. Pay for the pivot, all its neighbors, and the portion of
the far side covered by C in a single charge against the selected stable set. -/
theorem peel_charge {G : SimpleGraph V} {Y C : Finset V} {v : V} {m : ℕ} {τ R : ℝ}
    (hv : v ∈ Y) (hc : C ⊆ rowIn G v Y) (hm : (rowIn G v Y).card = m)
    (hr : 1 ≤ R) (cw : (m:ℝ)^τ ≤ (G.cliqueNum : ℝ)*C.card)
    (cover : ((coveredSide G v Y C).card : ℝ) ≤
      128 * ((G.cliqueNum : ℝ)*G.indepNum) * (m:ℝ)^(1-τ))
    (pay : 1 + (m:ℝ) + 128 * ((G.cliqueNum : ℝ)*G.indepNum) * (m:ℝ)^(1-τ)
      ≤ R * (m:ℝ)^τ) :
    ∃ T ⊂ Y, FullCross Gᶜ C T ∧ (Y.card : ℝ) ≤ T.card + R * ((G.cliqueNum : ℝ)*C.card) := by
  obtain ⟨T,ht,cross,hn⟩ := peel_remainder hv hc
  rw [hm] at hn
  have h₁ : (Y.card : ℝ) ≤ (T.card : ℝ) + 1 + m + (coveredSide G v Y C).card := by
    exact_mod_cast hn
  refine ⟨T,ht,cross,?_⟩
  rw [add_assoc,add_assoc] at h₁
  apply h₁.trans
  apply add_le_add_right
  rw [← add_assoc]
  exact ((add_le_add_right cover _).trans pay).trans
    (mul_le_mul_of_nonneg_left cw (zero_le_one.trans hr))

/-- Every member of the selected stable set obeys the pivot's degree cap
also after restricting to the covered side. -/
theorem cover_degree_cap {G : SimpleGraph V} {Y C : Finset V} {v : V} {m : ℕ}
    (h : ∀ a ∈ Y, (rowIn G a Y).card ≤ m) (hc : C ⊆ rowIn G v Y) :
    ∀ a ∈ C, (rowIn G a (coveredSide G v Y C)).card ≤ m := by
  intro a ha
  have hd : coveredSide G v Y C ⊆ Y := fun _ hb => (coveredSide_spec.mp hb).1
  exact (Finset.card_le_card (rowIn_mono G a hd)).trans (h _ (rowIn_spec.mp (hc ha)).1)

end Ehb
