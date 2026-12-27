module
public import QuarticAndSexticTwistsMordell.QstInterfaces
public import QuarticAndSexticTwistsMordell.QstQuarticGroups

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open Module

variable {ι V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Columns are global square classes. Rows are the linear functionals
annihilating the product of the local Kummer images. -/
noncomputable def descentOperator (res : (ι → ZMod 2) →ₗ[ZMod 2] V)
    (L : Subspace (ZMod 2) V) :
    (ι → ZMod 2) →ₗ[ZMod 2] (L.dualAnnihilator → ZMod 2) :=
  LinearMap.pi (fun f => f.val.comp res)

noncomputable def descentMatrix [Fintype ι] [DecidableEq ι]
    (res : (ι → ZMod 2) →ₗ[ZMod 2] V) (L : Subspace (ZMod 2) V) :
    Matrix L.dualAnnihilator ι (ZMod 2) :=
  LinearMap.toMatrix' (descentOperator res L)

theorem descent_criterion [Fintype ι] [DecidableEq ι]
    (res : (ι → ZMod 2) →ₗ[ZMod 2] V) (L : Subspace (ZMod 2) V) (x : ι → ZMod 2) :
    (descentMatrix res L).mulVec x = 0 ↔ res x ∈ L := by
  rw [descentMatrix, LinearMap.toMatrix'_mulVec,
    ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  exact ⟨fun h f hf => congrFun h ⟨f,hf⟩, fun h => funext (fun f => h f.val f.property)⟩

theorem selmer_nullity [Fintype ι]
    (res : (ι → ZMod 2) →ₗ[ZMod 2] V) (L : Subspace (ZMod 2) V) :
    finrank (ZMod 2) (descentOperator res L).range +
      finrank (ZMod 2) (descentOperator res L).ker = Fintype.card ι := by
  rw [LinearMap.finrank_range_add_finrank_ker, finrank_pi]

/-- Finite duality calculation. U is the global image, L the local conditions.
The arithmetic identification of the two perpendicular spaces is separate. -/
theorem cassels_ratio [FiniteDimensional (ZMod 2) V] (U L : Subspace (ZMod 2) V) :
    Nat.card ↥(U ⊓ L) * Nat.card V =
      Nat.card ↥(U.dualAnnihilator ⊓ L.dualAnnihilator) * Nat.card U * Nat.card L := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊔ L)
  rw [Submodule.dualAnnihilator_sup_eq] at h
  have hu := Submodule.finrank_sup_add_finrank_inf_eq U L
  have c (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] :
      Nat.card W = 2 ^ finrank (ZMod 2) W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [c ↥(U ⊓ L), c V, c ↥(U.dualAnnihilator ⊓ L.dualAnnihilator), c U, c L]
  simp only [← pow_add]
  congr 1
  omega

theorem cassels_normalized [FiniteDimensional (ZMod 2) V] (U L : Subspace (ZMod 2) V)
    (half : Nat.card V = Nat.card U * Nat.card U) :
    Nat.card ↥(U ⊓ L) * Nat.card U =
      Nat.card ↥(U.dualAnnihilator ⊓ L.dualAnnihilator) * Nat.card L := by
  have h := cassels_ratio U L
  rw [half, ← mul_assoc, mul_right_comm _ (Nat.card U) (Nat.card L)] at h
  apply Nat.eq_of_mul_eq_mul_right _ h
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  positivity

theorem factor_count_barrier {k r t f g : ℕ}
    (left : f ≤ k + 2) (right : g ≤ k + 2) (descent : 2*t + r + 2 ≤ f + g) :
    2*t + r ≤ 2*k + 2 := by omega

theorem one_factor_obstruction :
    ¬ ∃ f g : ℕ, f ≤ 1 + 2 ∧ g ≤ 1 + 2 ∧ 2*3 + 0 + 2 ≤ f + g := by omega

end QuarticAndSexticTwistsMordell
