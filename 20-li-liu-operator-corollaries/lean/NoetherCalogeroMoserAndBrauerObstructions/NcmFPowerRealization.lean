import NoetherCalogeroMoserAndBrauerObstructions.NcmFPowerAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open MvPolynomial

variable (k : Type*) [Field k] (n : ℕ)

def diagonalPoly (c : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval (fun i => C (c i) * X i)

theorem diagonalPoly_cancel (c d : Fin n → k) (h : ∀ i, d i * c i = 1) :
    (diagonalPoly k n c).comp (diagonalPoly k n d) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [diagonalPoly, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
  change C (d i) * (C (c i) * X i) = X i
  rw [← mul_assoc, ← map_mul, h i, map_one, one_mul]

def diagonalAction (c : Fin n → k) (hc : ∀ i, c i ≠ 0) :
    ratField k n ≃ₐ[k] ratField k n :=
  IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.ofAlgHom
    (diagonalPoly k n c) (diagonalPoly k n (fun i => (c i)⁻¹))
    (diagonalPoly_cancel k n _ _ fun i => inv_mul_cancel₀ (hc i))
    (diagonalPoly_cancel k n _ _ fun i => mul_inv_cancel₀ (hc i)))

theorem diagonalAction_root (c : Fin n → k) (hc : ∀ i, c i ≠ 0) (i : Fin n) :
    diagonalAction k n c hc (rootVar k n i) = algebraMap k _ (c i) * rootVar k n i := by
  unfold diagonalAction rootVar
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  change algebraMap _ (ratField k n) (diagonalPoly k n c (X i)) = _
  rw [diagonalPoly, aeval_X, map_mul, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

/-- Every allowed choice of scalars and permutation occurs, with exactly
one automorphism implementing the substitution. -/
theorem acts_exists_unique (m : ℕ) [NeZero m] (π : Equiv.Perm (Fin n)) (c : Fin n → k)
    (hc : ∀ i, c i ^ m = 1) :
    ∃! σ : ratField k n ≃ₐ[k] ratField k n, acts k m n σ π c := by
  have hn (i : Fin n) : c i ≠ 0 := by
    intro h
    exact zero_ne_one ((zero_pow (NeZero.ne m)).symm.trans (h ▸ hc i : (0 : k) ^ m = 1))
  let σ := (diagonalAction k n c hn).trans (permAction k n π)
  have hs : acts k m n σ π c := by
    refine ⟨hc, fun i => ?_⟩
    rw [show σ = (diagonalAction k n c hn).trans (permAction k n π) from rfl,
      AlgEquiv.trans_apply, diagonalAction_root, map_mul, AlgEquiv.commutes, permAction_rootVar]
  refine ⟨σ, hs, ?_⟩
  intro τ ht
  have h := Signed.rootExt k n τ.toAlgHom σ.toAlgHom fun i => (ht.2 i).trans (hs.2 i).symm
  exact AlgEquiv.ext fun x => AlgHom.congr_fun h x

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
