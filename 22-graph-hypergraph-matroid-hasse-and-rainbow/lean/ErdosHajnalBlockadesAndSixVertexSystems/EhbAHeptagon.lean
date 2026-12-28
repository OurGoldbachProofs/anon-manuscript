import ErdosHajnalBlockadesAndSixVertexSystems.EhbACycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def twoSteps (x y : Fin 7) : Prop := x = y ∨ x = y + 2 ∨ y = x + 2

theorem heptagon_steps : ∀ x y z : Fin 7,
    (SimpleGraph.cycleGraph 7).Adj x y → (SimpleGraph.cycleGraph 7).Adj y z → twoSteps x z := by
  unfold twoSteps
  decide +kernel

theorem heptagon_no_five : ∀ x y z : Fin 7,
    twoSteps x y → twoSteps y z → ¬ (SimpleGraph.cycleGraph 7).Adj z x := by
  unfold twoSteps
  decide +kernel

theorem heptagon_free :
    InducedFree (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 7) := by
  rintro ⟨e⟩
  have h₁ := heptagon_steps (e 0) (e 1) (e 2) (e.map_rel_iff.mpr (by decide))
    (e.map_rel_iff.mpr (by decide))
  have h₂ := heptagon_steps (e 2) (e 3) (e 4) (e.map_rel_iff.mpr (by decide))
    (e.map_rel_iff.mpr (by decide))
  exact heptagon_no_five _ _ _ h₁ h₂ (e.map_rel_iff.mpr (by decide))

/-- A permutation sending every vertex to a neighbour takes any
independent set injectively into its complement. -/
theorem independent_permutation_bound {V : Type} [Finite V] {G : SimpleGraph V}
    (f : V → V) (hi : Function.Injective f) (he : ∀ v, G.Adj v (f v)) :
    2 * G.indepNum ≤ Nat.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hn (x : s) : f x.val ∉ s :=
    fun h => hs.isIndepSet x.property h (he _).ne (he _)
  let t := (s : Set V)
  let g : t → ↥(tᶜ : Set V) := fun x => ⟨f x.val, hn x⟩
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have hb := Nat.card_le_card_of_injective g hg
  have hcard : Nat.card t = G.indepNum := by
    change Nat.card s = _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs.card_eq]
  rw [← order_parts t]
  omega

theorem heptagon_extrema :
    (SimpleGraph.cycleGraph 7).cliqueNum = 2 ∧ (SimpleGraph.cycleGraph 7).indepNum = 3 := by
  let G := SimpleGraph.cycleGraph 7
  have hω : G.cliqueNum < 3 := by
    apply clique_free_iff_lt.mp
    apply no_triangle
    unfold G
    decide +kernel
  have hα : 2 * G.indepNum ≤ 7 := by
    exact (independent_permutation_bound (G := G) (fun x => x + 1)
      (fun _ _ h => add_right_cancel h) (by unfold G; decide +kernel)).trans_eq (Nat.card_fin 7)
  change G.cliqueNum = 2 ∧ G.indepNum = 3
  have hω' : G.cliqueNum = 2 := by
    by_contra! hn
    have h := ramsey_binomial G 1 3 (by omega)
      (by rw [SimpleGraph.cliqueNum_compl]; omega)
    rw [Nat.card_fin] at h
    exact (by decide : ¬7 < (1 + 3).choose 1) h
  refine ⟨hω', ?_⟩
  by_contra! hn
  have h := ramsey_binomial G 2 2 hω'.le (by rw [SimpleGraph.cliqueNum_compl]; omega)
  rw [Nat.card_fin] at h
  exact (by decide : ¬7 < (2 + 2).choose 2) h

end Ehb
