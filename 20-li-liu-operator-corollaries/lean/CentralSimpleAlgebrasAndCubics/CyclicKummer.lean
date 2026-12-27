import CentralSimpleAlgebrasAndCubics.CyclicPresentation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

variable {F : Type*} [Field F]

abbrev polynomial (a : F) := Polynomial.X ^ 3 - Polynomial.C a

abbrev Kummer (a : F) := AdjoinRoot (polynomial a)

def alpha (a : F) : Kummer a := AdjoinRoot.root (polynomial a)

theorem alpha_cube (a : F) : alpha a ^ 3 = algebraMap F _ a :=
  root_X_pow_sub_C_pow 3 a

theorem cubic_dim (a : F) : Module.finrank F (Kummer a) = 3 := by
  have h : polynomial a ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) a
  rw [(AdjoinRoot.powerBasis h).finrank, AdjoinRoot.powerBasis_dim]
  exact Polynomial.natDegree_X_pow_sub_C a

theorem cubic_finite (a : F) : Module.Finite F (Kummer a) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasisAux
    (show polynomial a ≠ 0 from Polynomial.X_pow_sub_C_ne_zero (by decide) a))

variable {a b ω : F}

theorem cubic_field (ha : ∀ s : F, s^3 ≠ a) : Irreducible (polynomial a) :=
  irreducible_X_pow_sub_C_of_prime (by decide) ha

def sigma (a : F) (hw : IsPrimitiveRoot ω 3) : Kummer a ≃ₐ[F] Kummer a :=
  autAdjoinRootXPowSubC 3 a (rootsOfUnity.mkOfPowEq ω hw.pow_eq_one)

theorem sigma_alpha (a : F) (hw : IsPrimitiveRoot ω 3) :
    sigma a hw (alpha a) = ω • alpha a := by
  rw [sigma, alpha, autAdjoinRootXPowSubC_root, rootsOfUnity.val_mkOfPowEq_coe]

theorem sigma_pow_alpha (a : F) (hw : IsPrimitiveRoot ω 3) (n : ℕ) :
    (sigma a hw ^ n) (alpha a) = ω ^ n • alpha a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgEquiv.mul_apply, sigma_alpha, map_smul, ih, smul_smul, ← pow_succ']

theorem sigma_order (a : F) (hw : IsPrimitiveRoot ω 3) : sigma a hw ^ 3 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  change (sigma a hw ^ 3) (alpha a) = alpha a
  rw [sigma_pow_alpha, hw.pow_eq_one, one_smul]

theorem sigma_cube (hw : IsPrimitiveRoot ω 3) (z : Kummer a) :
    sigma a hw (sigma a hw (sigma a hw z)) = z := by
  have h := congrArg (fun f : Kummer a ≃ₐ[F] Kummer a => f z) (sigma_order a hw)
  simpa [pow_succ, AlgEquiv.mul_apply] using h

theorem norm_orbit (ha : ∀ s : F, s^3 ≠ a) (hw : IsPrimitiveRoot ω 3) (z : Kummer a) :
    algebraMap F _ (Algebra.norm F z) = z * sigma a hw z * sigma a hw (sigma a hw z) := by
  classical
  have hir := cubic_field ha
  have h := Fact.mk hir
  have hω : (primitiveRoots 3 F).Nonempty :=
    ⟨ω, (mem_primitiveRoots (by decide)).mpr hw⟩
  let hs := isSplittingField_AdjoinRoot_X_pow_sub_C hω hir
  let hg := isGalois_of_isSplittingField_X_pow_sub_C hω hir (Kummer a)
  let hf := cubic_finite a
  let f : Fin 3 → (Kummer a ≃ₐ[F] Kummer a) := fun i => sigma a hw ^ i.val
  have hf' : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i j he
      have hu := congrArg (fun g : Kummer a ≃ₐ[F] Kummer a => g (alpha a)) he
      change (sigma a hw ^ i.val) (alpha a) = (sigma a hw ^ j.val) (alpha a) at hu
      rw [sigma_pow_alpha, sigma_pow_alpha] at hu
      have hn : alpha a ≠ 0 := root_X_pow_sub_C_ne_zero (by decide) a
      exact Fin.ext (hw.pow_inj i.isLt j.isLt (smul_left_injective F hn hu))
    · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        cubic_dim]
  rw [Algebra.norm_eq_prod_automorphisms]
  have hprod := Fintype.prod_bijective f hf' (fun i => f i z)
    (fun σ => σ z) (fun _ => rfl)
  rw [← hprod, Fin.prod_univ_three]
  simp [f, sq, AlgEquiv.mul_apply]

variable {A : Type*} [Ring A] [Algebra F A] {x y : A}

/-- Evaluation in a possibly noncommutative target, factoring through the principal ideal. -/
def evaluate (hx : x^3 = algebraMap F _ a) : Kummer a →ₐ[F] A :=
  Ideal.Quotient.liftₐ (Ideal.span {polynomial a}) (Polynomial.aeval x) (by
    change Ideal.span {polynomial a} ≤ RingHom.ker (Polynomial.aeval x)
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [polynomial, hx])

theorem evaluate_alpha (hx : x^3 = algebraMap F _ a) :
    evaluate hx (alpha a) = x :=
  Polynomial.aeval_X x

theorem twisted (hx : x^3 = algebraMap F _ a) (hw : IsPrimitiveRoot ω 3)
    (hxy : y * x = ω • (x * y)) (z : Kummer a) :
    y * evaluate hx z = evaluate hx (sigma a hw z) * y := by
  have h : z ∈ Algebra.adjoin F ({alpha a} : Set (Kummer a)) := by
    rw [alpha, AdjoinRoot.adjoinRoot_eq_top]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem t ht =>
    rw [Set.mem_singleton_iff] at ht
    rw [ht, evaluate_alpha, sigma_alpha, map_smul, evaluate_alpha, smul_mul_assoc, hxy]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes, Algebra.commutes]
  | add p q _ _ hp hq => rw [map_add, map_add, map_add, mul_add, add_mul, hp, hq]
  | mul p q _ _ hp hq =>
    rw [map_mul, map_mul, map_mul, ← mul_assoc, hp, mul_assoc, hq, mul_assoc]

end Cyclic
end CentralSimpleAlgebrasAndCubics
end
