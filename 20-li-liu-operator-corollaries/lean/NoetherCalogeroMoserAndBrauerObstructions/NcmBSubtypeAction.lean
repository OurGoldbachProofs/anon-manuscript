import NoetherCalogeroMoserAndBrauerObstructions.NcmBDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Equiv Equiv.Perm

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Extension by the identity outside the support set. -/
def brauerExtend (p : X → Prop) [DecidablePred p] :
    alternatingGroup (Subtype p) →* alternatingGroup X where
  toFun g := ⟨ofSubtype g.val, by rw [mem_alternatingGroup, sign_ofSubtype]; exact g.property⟩
  map_one' := Subtype.ext ofSubtype.map_one
  map_mul' g h := Subtype.ext (ofSubtype.map_mul g.val h.val)

theorem brauerExtend_injective (p : X → Prop) [DecidablePred p] :
    Function.Injective (brauerExtend p) := by
  intro g h e
  exact Subtype.ext (ofSubtype_injective (congrArg Subtype.val e))

theorem brauerExtend_fixes {p : X → Prop} [DecidablePred p]
    (g : alternatingGroup (Subtype p)) (x : X) (hx : ¬p x) :
    brauerExtend p g • x = x := ofSubtype_apply_of_not_mem g.val hx

theorem brauerExtend_range (p : X → Prop) [DecidablePred p] (g : alternatingGroup X)
    (hg : ∀ x, ¬p x → g • x = x) : g ∈ (brauerExtend p).range := by
  have h : ∀ x, p (g.val x) ↔ p x := by
    intro x
    by_cases hx : p x
    · refine iff_of_true ?_ hx
      by_contra hn
      have e : g.val (g.val x) = g.val x := hg _ hn
      exact hn ((g.val.injective e).symm ▸ hx)
    · rw [show g.val x = x from hg _ hx]
  have ht : ofSubtype (g.val.subtypePerm h) = g.val :=
    ofSubtype_subtypePerm h (fun x hx => by
      by_contra hn
      exact hx (hg x hn))
  refine ⟨⟨g.val.subtypePerm h, ?_⟩, Subtype.ext ht⟩
  rw [mem_alternatingGroup, ← sign_ofSubtype, ht]
  exact g.property

theorem brauer_split_image {G H : Type} [Group G] [Group H] (c : unramifiedCocycles G)
    (j : H →* G) (hj : Function.Injective j) (hs : Subsingleton (BogomolovMultiplier H)) :
    SplitsOnSubgroup c.val j.range := by
  obtain ⟨f,hf⟩ := brauer_pullback_splits c j hs
  refine ⟨f ∘ Function.invFun j, ?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  simp only [Function.comp_apply, ← map_mul, Function.leftInverse_invFun hj _, hf]

end NoetherCalogeroMoserAndBrauerObstructions
