import CondensedDeep.IdentityMoment
import CondensedDeep.IdentityCode

/-! The third moment of the number of invariant subspaces in arbitrary dimension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
namespace CondensedDeep.Grass
open Module Finset
open scoped Classical
attribute [local instance] tupleAction

variable {q : ℕ} [Fact q.Prime] {V : Type} [AddCommGroup V] [Module (ZMod q) V]

lemma orbit_of_matches {X Y : Fin 3 → Submodule (ZMod q) V} (h : Matches X Y) :
    MulAction.orbitRel (V ≃ₗ[ZMod q] V) (Fin 3 → Submodule (ZMod q) V) Y X := by
  obtain ⟨e,he⟩ := h
  apply MulAction.orbitRel_apply.mpr
  refine MulAction.mem_orbit_iff.mpr ⟨e,funext fun i => ?_⟩
  change (X i).map e.toLinearMap = _
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  rw [Submodule.mem_comap,LinearEquiv.coe_toLinearMap]
  simpa only [LinearEquiv.apply_symm_apply] using (he i (e.symm x)).symm

theorem triple_orbit_bound (q : ℕ) [Fact q.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod q) V] [FiniteDimensional (ZMod q) V] :
    configurationCount q V 3 ≤ (finrank (ZMod q) V + 1)^8 := by
  let n := finrank (ZMod q) V
  let Ω := Quotient (MulAction.orbitRel (V ≃ₗ[ZMod q] V) (Fin 3 → Submodule (ZMod q) V))
  choose c hc _ he using fun z : Ω => encode_exists n z.out rfl
  let f (z : Ω) (i : Fin 8) : Fin (n+1) := ⟨c z i,Nat.lt_succ_of_le (hc z i)⟩
  have hi : Function.Injective f := by
    intro x y h
    have hxy : c x = c y := funext fun i => congrArg Fin.val (congrFun h i)
    have hs := encode_matches n (c x) (he x) (hxy.symm ▸ he y) rfl
    exact (Quotient.out_eq x).symm.trans
      ((Quotient.sound (orbit_of_matches hs)).symm.trans (Quotient.out_eq y))
  have hh := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin] at hh
  exact hh

theorem third_moment [Fintype V] [Fintype (Module.End (ZMod q) V)]
    (hq : 2*finrank (ZMod q) V ≤ q) (r : ℕ) :
    ∑ A : Module.End (ZMod q) V, (invariantSpaces r A).card^3 ≤
      2 * (finrank (ZMod q) V + 1)^8 * q^(finrank (ZMod q) V * finrank (ZMod q) V) :=
  (subspace_moment hq r 3).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (triple_orbit_bound q V)))

end CondensedDeep.Grass
