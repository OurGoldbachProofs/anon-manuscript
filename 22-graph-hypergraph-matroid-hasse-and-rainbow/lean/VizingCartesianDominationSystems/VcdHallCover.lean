import VizingCartesianDominationSystems.VcdReach
import Mathlib.Combinatorics.Hall.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

def Link (P U : Finset V) (n : ℕ) (x : P) : U ⊕ Fin n → Prop
  | .inl y => Meet G x y
  | .inr _ => True

theorem hall_cover (P U : Finset V) (n : ℕ)
    (h : ∀ T ⊆ P, T.card ≤ (reachSet G U T).card + n) :
    ∃ f : P → U ⊕ Fin n, Function.Injective f ∧ ∀ x, Link G P U n x (f x) := by
  classical
  let F := fun x : P => select Finset.univ (Link G P U n x)
  suffices he : ∀ B : Finset P, B.card ≤ (B.biUnion F).card by
    obtain ⟨f,hf,ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp he
    exact ⟨f,hf,fun x => (selected.mp (ht x)).2⟩
  intro B
  by_cases hb : B.Nonempty
  · let T := B.image Subtype.val
    let Y := reachSet G U T
    have hs : T ⊆ P := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
      exact v.property
    have hi : Y ⊆ U := sub_select _ _
    let e : Y ⊕ Fin n → U ⊕ Fin n := Sum.map (fun y => ⟨y.val,hi y.property⟩) id
    have hinj : Function.Injective e := by
      rintro (u|u) (v|v) he <;> simp [e] at he ⊢ <;> exact he
    have hm : Finset.univ.image e ⊆ B.biUnion F := by
      intro y hy
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
      rcases v with v|v
      · obtain ⟨x,hx,hh⟩ := (selected.mp v.property).2
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
        subst x
        exact Finset.mem_biUnion.mpr ⟨z,hz,selected.mpr ⟨Finset.mem_univ _,hh⟩⟩
      · obtain ⟨z,hz⟩ := hb
        exact Finset.mem_biUnion.mpr ⟨z,hz,selected.mpr ⟨Finset.mem_univ _,trivial⟩⟩
    have hh := Finset.card_le_card hm
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_fin] at hh
    have ht : T.card = B.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← ht]
    exact (h T hs).trans hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp hb]

end VizingCartesianDominationSystems
