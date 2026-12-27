import AlonTarsiAndRotaBasisSystems.AtrDriskoTransport
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# A common subspace for edge transformations

If every additive perturbation takes values in a subspace `U` and
annihilates `U`, a basis beginning with a basis of `U` triangularizes
all transformations simultaneously.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Drisko

noncomputable section

variable {n m : ℕ} {K : Type*} [Field K] {Y : Type*} [AddCommGroup Y] [Module K Y]

theorem adapted [FiniteDimensional K Y] (hy : Module.finrank K Y = m) (U : Submodule K Y) :
    ∃ E : Module.Basis (Fin m) K Y,
      ∀ i j, j ≤ i → E j ∈ U ∨ ∀ x ∈ U, E.repr x i = 0 := by
  obtain ⟨V, hv⟩ := U.exists_isCompl
  let u := Module.finBasis K U
  let v := Module.finBasis K V
  let g := U.prodEquivOfIsCompl V hv
  have hd : Module.finrank K U + Module.finrank K V = m :=
    Module.finrank_prod.symm.trans (g.finrank_eq.trans hy)
  let e := finSumFinEquiv.trans (finCongr hd)
  let B := (u.prod v).map g
  refine ⟨B.reindex e, ?_⟩
  intro i j hij
  obtain ⟨a, rfl⟩ := e.surjective j
  obtain ⟨b, rfl⟩ := e.surjective i
  rcases a with a | a
  · left
    rw [Module.Basis.reindex_apply, e.symm_apply_apply]
    change ((u.prod v).map g) (Sum.inl a) ∈ U
    rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
    exact Submodule.coe_mem _
  · rcases b with b | b
    · have h : Module.finrank K U + a.val ≤ b.val := by
        change (e (Sum.inr a)).val ≤ (e (Sum.inl b)).val at hij
        simpa [e] using hij
      exact False.elim ((b.isLt.not_ge) ((Nat.le_add_right _ _).trans h))
    · right
      intro x hx
      rw [Module.Basis.repr_reindex_apply, e.symm_apply_apply]
      change ((u.prod v).map g).repr x (Sum.inr b) = 0
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr,
        (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero U V hv).mpr hx, map_zero]
      rfl

/-- In one choice of coordinates, every edge matrix is unitriangular. -/
theorem triangularize [FiniteDimensional K Y] (hy : Module.finrank K Y = m)
    (U : Submodule K Y) (L : Fin n × Fin m → Y →ₗ[K] Y)
    (hr : ∀ e x, L e x - x ∈ U) (hk : ∀ e, ∀ x ∈ U, L e x = x) :
    ∃ E : Module.Basis (Fin m) K Y, Unitriangular (fun e => LinearMap.toMatrix E E (L e)) := by
  obtain ⟨E, hE⟩ := adapted hy U
  have he (e : Fin n × Fin m) (i j : Fin m) (h : j ≤ i) :
      LinearMap.toMatrix E E (L e) i j = (if j = i then 1 else 0) := by
    rw [LinearMap.toMatrix_apply, ← E.repr_self_apply j i]
    rcases hE i j h with hj | hi
    · rw [hk e _ hj]
    · have hz := hi _ (hr e (E j))
      rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at hz
      exact hz
  exact ⟨E, fun e i j h => (he e i j h.le).trans (ite_eq_right h.ne),
    fun e i => (he e i i le_rfl).trans (ite_eq_left rfl)⟩

/-- Basis assignment with linear maps that are the identity on a subspace
and induce the identity on the quotient. -/
theorem subspace_assignments [FiniteDimensional K Y] (hy : Module.finrank K Y = m)
    {W : Ports n m} (hs : Simple W) (ht : (coversSum m (neighbors W) : K) ≠ 0)
    (U : Submodule K Y) (L : Fin n × Fin m → Y →ₗ[K] Y)
    (hr : ∀ e x, L e x - x ∈ U) (hk : ∀ e, ∀ x ∈ U, L e x = x)
    (B : Fin n → Fin m → Y) (hb : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Palette n m, ∀ j : Fin n, LinearIndependent K
      (fun l : Fin m => L (j,l) (B (W (j,l)).1 (σ (W (j,l)).1 (W (j,l)).2))) := by
  obtain ⟨E, hE⟩ := triangularize hy U L hr hk
  have hn (i : Fin n) : (E.toMatrix (B i)).det ≠ 0 := by
    rw [← Module.Basis.det_apply, ← isUnit_iff_ne_zero, ← E.is_basis_iff_det]
    exact ⟨hb i, (hb i).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hy])⟩
  obtain ⟨σ, hσ⟩ := assignments hs hE ht (fun i => E.toMatrix (B i)) hn
  refine ⟨σ, fun j => ?_⟩
  let v : Fin m → Y := fun l => L (j,l) (B (W (j,l)).1 (σ (W (j,l)).1 (W (j,l)).2))
  have he : receive W (fun e => LinearMap.toMatrix E E (L e))
      (fun i => E.toMatrix (B i)) σ j = E.toMatrix v := by
    ext k l
    exact congrFun (LinearMap.toMatrix_mulVec_repr E E (L (j,l))
      (B (W (j,l)).1 (σ (W (j,l)).1 (W (j,l)).2))) k
  have h := hσ j
  rw [he, ← Module.Basis.det_apply] at h
  exact (E.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)).1

end

end Atr.Drisko
