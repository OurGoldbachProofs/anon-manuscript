import ErdosHajnalBlockadesAndSixVertexSystems.EhbGRemoval
import ErdosHajnalBlockadesAndSixVertexSystems.EhbFCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type}

/-- The sparse deletion step for the pentagon. The local criticality bound
is only needed on proper subsets of X. In the budget condition m need not
be the original maximum degree, since the live degree decreases during peeling. -/
theorem sparse_peel [Fintype V] {G : SimpleGraph V} {τ R : ℝ} {X : Finset V}
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hr : 1 ≤ R)
    (hf : InducedFree (SimpleGraph.cycleGraph 5) G)
    (crit : ∀ S ⊂ X, ∃ I ⊆ S, Gᶜ.IsClique I ∧
      (S.card : ℝ)^τ ≤ (G.cliqueNum : ℝ)*I.card)
    (budget : ∀ m : ℕ, 0 < m → (∃ a ∈ X, m ≤ (rowIn G a X).card) →
      1 + (m:ℝ) + 128 * ((G.cliqueNum : ℝ)*G.indepNum) * (m:ℝ)^(1-τ)
        ≤ R * (m:ℝ)^τ) :
    (X.card : ℝ) ≤ R * ((G.cliqueNum : ℝ)*G.indepNum) := by
  classical
  have step : ∀ Y ⊆ X, Y.Nonempty → ∃ C ⊆ Y, Gᶜ.IsClique C ∧
      ∃ T ⊂ Y, FullCross Gᶜ C T ∧
      (Y.card : ℝ) ≤ T.card + R * ((G.cliqueNum : ℝ)*C.card) := by
    intro Y hy hne
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image Y (fun a => (rowIn G a Y).card) hne
    let m := (rowIn G v Y).card
    rcases Nat.eq_zero_or_pos m with e|hm
    · exact peel_isolated hv e hr
    obtain ⟨C,hc,stable,wt⟩ := crit _ (row_proper (G := G) hv hy)
    have hcY : C ⊆ Y := fun _ ha => (rowIn_spec.mp (hc ha)).1
    have hd := coveredSide_subset G v Y C
    have bound := cover_stable (G := G) (v := v) (C := C) (D := coveredSide G v Y C)
      (m := m) ht ht' hf stable
      (fun _ ha => (rowIn_spec.mp (hc ha)).2)
      (fun _ hb => (coveredSide_spec.mp hb).2.1)
      (fun _ hb => (coveredSide_spec.mp hb).2.2)
      (cover_degree_cap hmax hc) (fun S hs => crit S (far_proper hv hy (hs.trans hd)))
    have cost := budget m hm ⟨v,hy hv,Finset.card_le_card (rowIn_mono G v hy)⟩
    exact ⟨C,hcY,stable,peel_charge hv hc rfl hr wt bound cost⟩
  obtain ⟨I,_,hi,hx⟩ := stable_removals step (Finset.Subset.refl X)
  have bound := hi.card_le_cliqueNum
  rw [SimpleGraph.cliqueNum_compl] at bound
  exact hx.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)) (zero_le_one.trans hr))

end Ehb
