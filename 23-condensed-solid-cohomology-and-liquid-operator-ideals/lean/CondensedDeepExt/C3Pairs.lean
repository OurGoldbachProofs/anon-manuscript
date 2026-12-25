import CondensedDeepExt.C3Uniform
import CondensedDeepExt.C3Flag
noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Descent
open scoped Classical
namespace CondensedDeepExt.C3Mean
variable {q : ℕ} [Fact q.Prime]


variable {X Y V J : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] [AddCommGroup J]
  [Module (ZMod q) X] [Module (ZMod q) Y] [Module (ZMod q) V] [Module (ZMod q) J]
  [Fintype X] [Fintype Y] [Fintype V] [Fintype J]

scoped instance homFinite {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module (ZMod q) A]
    [Module (ZMod q) B] [Finite A] [Finite B] : Fintype (A →ₗ[ZMod q] B) :=
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  Fintype.ofInjective (fun u => (u : A → B)) DFunLike.coe_injective

omit [Fintype X] [Fintype V] [Fintype J] in
lemma range_reduce (L : X →ₗ[(ZMod q)] J) (R : J →ₗ[(ZMod q)] V) (U : Submodule (ZMod q) V) :
    LinearMap.range (U.mkQ ∘ₗ (R ∘ₗ L)) =
      LinearMap.range (U.mkQ ∘ₗ R ∘ₗ (LinearMap.range L).subtype) := by
  have h : L.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  exact LinearMap.range_comp_of_range_eq_top
    (U.mkQ ∘ₗ R ∘ₗ (LinearMap.range L).subtype) h

omit [Fintype X] in
lemma reduce_right (L : X →ₗ[(ZMod q)] J) (U : Submodule (ZMod q) V)
    (f : ℕ → ℝ) :
    avg (fun R : J →ₗ[(ZMod q)] V => f (finrank (ZMod q) (LinearMap.range (U.mkQ ∘ₗ (R ∘ₗ L))))) =
    avg (fun R : (LinearMap.range L) →ₗ[(ZMod q)] (V ⧸ U) => f (finrank (ZMod q) (LinearMap.range R))) := by
  refine Eq.trans (avg_congr (fun R => congrArg (fun W : Submodule (ZMod q) (V ⧸ U) => f (finrank (ZMod q) W)) (range_reduce L R U))) ?_
  refine avg_surj (fun R => U.mkQ ∘ₗ R ∘ₗ (LinearMap.range L).subtype) ?_ ?_
    (fun R => f (finrank (ZMod q) (LinearMap.range R)))
  · intro R S
    ext
    simp
  obtain ⟨s,hs⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨p,hp⟩ := (LinearMap.range L).subtype.exists_leftInverse_of_injective
    (LinearMap.range L).ker_subtype
  intro R
  refine ⟨s ∘ₗ R ∘ₗ p, ?_⟩
  change (U.mkQ ∘ₗ s) ∘ₗ R ∘ₗ (p ∘ₗ (LinearMap.range L).subtype) = _
  rw [hs,hp,LinearMap.id_comp, LinearMap.comp_id]

lemma reduce_left (U : Submodule (ZMod q) V) (f : (U →ₗ[(ZMod q)] J) → ℝ) :
    avg (fun L : V →ₗ[(ZMod q)] J => f (L ∘ₗ U.subtype)) = avg f := by
  refine avg_surj (fun L => L ∘ₗ U.subtype) (fun _ _ => rfl) ?_ f
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  intro L
  refine ⟨L ∘ₗ p, ?_⟩
  change L ∘ₗ (p ∘ₗ U.subtype) = _
  rw [hp,LinearMap.comp_id]

end CondensedDeepExt.C3Mean
