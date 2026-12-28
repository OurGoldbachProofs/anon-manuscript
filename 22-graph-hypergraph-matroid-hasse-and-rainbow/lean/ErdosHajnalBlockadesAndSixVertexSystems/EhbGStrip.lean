import ErdosHajnalBlockadesAndSixVertexSystems.EhbBGyarfasStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type}

/-- The portion of the far side hit by the selected neighbors. -/
noncomputable def coveredSide (G : SimpleGraph V) (v : V) (Y C : Finset V) : Finset V := by
  classical
  exact (farSide G v Y).filter (fun y => ∃ x ∈ C, G.Adj x y)

theorem coveredSide_spec {G : SimpleGraph V} {v y : V} {Y C : Finset V} :
    y ∈ coveredSide G v Y C ↔ y ∈ Y ∧ Gᶜ.Adj v y ∧ ∃ x ∈ C, G.Adj x y := by
  classical
  simp only [coveredSide, Finset.mem_filter, farSide_spec, and_assoc]

theorem coveredSide_subset (G : SimpleGraph V) (v : V) (Y C : Finset V) :
    coveredSide G v Y C ⊆ farSide G v Y :=
  fun _ h => farSide_spec.mpr ⟨(coveredSide_spec.mp h).1,(coveredSide_spec.mp h).2.1⟩

theorem row_proper {G : SimpleGraph V} {v : V} {Y X : Finset V}
    (hv : v ∈ Y) (hy : Y ⊆ X) : rowIn G v Y ⊂ X := by
  refine (Finset.ssubset_iff_of_subset (fun _ h => hy (rowIn_spec.mp h).1)).mpr ?_
  exact ⟨v,hy hv,fun h => (rowIn_spec.mp h).2.ne rfl⟩

theorem far_proper {G : SimpleGraph V} {v : V} {Y T X : Finset V}
    (hv : v ∈ Y) (hy : Y ⊆ X) (ht : T ⊆ farSide G v Y) : T ⊂ X := by
  refine (Finset.ssubset_iff_of_subset (fun _ h => hy (farSide_spec.mp (ht h)).1)).mpr ?_
  exact ⟨v,hy hv,fun h => (farSide_spec.mp (ht h)).2.ne rfl⟩

/-- A pivot separates the chosen neighbors from the whole uncovered far side. -/
theorem peel_remainder {G : SimpleGraph V} {v : V} {Y C : Finset V}
    (hv : v ∈ Y) (hc : C ⊆ rowIn G v Y) :
    ∃ T ⊂ Y, FullCross Gᶜ C T ∧
      Y.card ≤ T.card + 1 + (rowIn G v Y).card + (coveredSide G v Y C).card := by
  classical
  let D := coveredSide G v Y C
  have hd : D ⊆ farSide G v Y := coveredSide_subset _ _ _ _
  refine ⟨farSide G v Y \ D,far_proper hv (Finset.Subset.refl Y) Finset.sdiff_subset,?_,?_⟩
  · intro x hx y hy
    have h₁ := (rowIn_spec.mp (hc hx)).2
    obtain ⟨h₂,h₃⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨h₄,h₅⟩ := farSide_spec.mp h₂
    rw [SimpleGraph.compl_adj]
    refine ⟨?_,fun e => h₃ (coveredSide_spec.mpr ⟨h₄,h₅,x,hx,e⟩)⟩
    rintro rfl
    exact ((SimpleGraph.compl_adj _ _ _).mp h₅).2 h₁
  · have h₁ := farSide_card G v Y
    have h₂ := Finset.card_sdiff_add_card_eq_card hd
    change Y.card ≤ (farSide G v Y \ D).card + 1 + (rowIn G v Y).card + D.card
    omega

/-- The isolated pivot pays for itself. This separate case avoids
dividing by a zero degree or charging a zero-sized stable set. -/
theorem peel_isolated [Fintype V] {G : SimpleGraph V} {v : V} {Y : Finset V} {R : ℝ}
    (hv : v ∈ Y) (hm : (rowIn G v Y).card = 0) (hr : 1 ≤ R) :
    ∃ C ⊆ Y, Gᶜ.IsClique C ∧ ∃ T ⊂ Y, FullCross Gᶜ C T ∧
      (Y.card : ℝ) ≤ T.card + R * ((G.cliqueNum : ℝ)*C.card) := by
  have hc : G.IsClique ({v} : Finset V) := by simp [SimpleGraph.IsClique]
  have h₁ : 1 ≤ G.cliqueNum := by simpa only [Finset.card_singleton] using hc.card_le_cliqueNum
  have h₂ : (1:ℝ) ≤ R * (G.cliqueNum : ℝ) :=
    one_le_mul_of_one_le_of_one_le hr (by exact_mod_cast h₁)
  refine ⟨{v},Finset.singleton_subset_iff.mpr hv,by simp [SimpleGraph.IsClique],
    farSide G v Y,far_proper hv (Finset.Subset.refl _) (Finset.Subset.refl _),?_,?_⟩
  · intro x hx y hy
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact (farSide_spec.mp hy).2
  · have h₃ := farSide_card G v Y
    rw [hm,add_zero] at h₃
    rw [Finset.card_singleton,Nat.cast_one,mul_one]
    exact le_trans (by exact_mod_cast h₃) (add_le_add_right h₂ _)

end Ehb
