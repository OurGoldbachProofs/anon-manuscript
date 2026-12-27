import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open scoped TensorProduct
open ExteriorAlgebra
variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]

def mixed (K U : Type*) [Field K] [AddCommGroup U] [Module K U] :=
  Algebra.adjoin K {x : ExteriorAlgebra K (U × U) |
    ∃ a b : U, x = ι K (a,0) * ι K (0,b)}

theorem mixedProjection (x : ExteriorAlgebra K (U × U)) (h : x ∈ mixed K U)
    (f : U × U →ₗ[K] U) (hf : (∀ a, f (a,0) = 0) ∨ (∀ b, f (0,b) = 0)) :
    ExteriorAlgebra.map f x = ExteriorAlgebra.map (0 : U × U →ₗ[K] U) x := by
  apply (AlgHom.mem_equalizer _ _ _).mp
  refine Algebra.adjoin_le (S := AlgHom.equalizer _ _) ?_ h
  rintro _ ⟨a,b,rfl⟩
  rw [SetLike.mem_coe, AlgHom.mem_equalizer, map_mul, map_mul, map_apply_ι, map_apply_ι,
    map_apply_ι, map_apply_ι]
  rcases hf with e|e <;> simp [e]

theorem zeroTop (u : ⋀[K]^4 U) :
    ExteriorAlgebra.map (0 : U →ₗ[K] U) u.val = 0 := by
  obtain ⟨x,mem⟩ := u
  change ExteriorAlgebra.map (0 : U →ₗ[K] U) x = 0
  rw [← ιMulti_span_fixedDegree] at mem
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [map_apply_ιMulti, ιMulti_succ_apply]
    simp
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul a x _ hx => rw [map_smul,hx,smul_zero]

def extremes (u v : ⋀[K]^4 U) :=
  ExteriorAlgebra.map (LinearMap.inl K U U) u.val +
  ExteriorAlgebra.map (LinearMap.inr K U U) v.val

theorem weilWall (u v : ⋀[K]^4 U) : extremes u v ∈ mixed K U ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h1 := mixedProjection _ h (LinearMap.fst K U U) (.inr fun _ => rfl)
    have h2 := mixedProjection _ h (LinearMap.snd K U U) (.inl fun _ => rfl)
    simp only [extremes, map_add, ← AlgHom.comp_apply, map_comp_map, LinearMap.fst_comp_inl,
      LinearMap.snd_comp_inl, LinearMap.fst_comp_inr, LinearMap.snd_comp_inr,
      LinearMap.zero_comp, ExteriorAlgebra.map_id, AlgHom.id_apply, zeroTop, add_zero, zero_add]
      at h1 h2
    exact ⟨Subtype.ext h1, Subtype.ext h2⟩
  · rintro ⟨rfl,rfl⟩
    simp [extremes]

abbrev Half (K : Type*) := Fin 4 → K

theorem wedgeDimensions (K : Type*) [Field K] :
    Module.finrank K (⋀[K]^4 (Half K × Half K)) = 70 ∧
    Module.finrank K ((⋀[K]^4 (Half K)) × (⋀[K]^4 (Half K))) = 2 ∧
    Module.finrank K ((⋀[K]^2 (Half K)) ⊗[K] (⋀[K]^2 (Half K))) = 36 := by
  simp only [Module.finrank_tensorProduct, Module.finrank_prod, exteriorPower.finrank_eq,
    Half, Module.finrank_pi, Fintype.card_fin]
  decide

end KugaSatakeCliffordLifting
