import AlgebraicLifting.Intersection.FaceCharacter

/-! Sparse elimination on the torus. In rank one the integral relation
lattice gives a single binomial equation in the nonzero coefficients. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Resultants
variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

theorem torus_relations_iff [IsAlgClosed K] (v : I → J → ℤ) (c : I → Kˣ) :
    (∃ x : J → Kˣ, ∀ i, ∏ j, x j ^ v i j = c i) ↔
      ∀ z : I → ℤ, ∑ i, z i • v i = 0 → ∏ i, c i ^ z i = 1 := by
  classical
  have cancel (u : Kˣ) : (Additive.ofMul u).toMul = u := rfl
  let b := Pi.basisFun ℤ I
  let a := Pi.basisFun ℤ J
  let F := b.constr ℤ v
  let G := b.constr ℤ (fun i => Additive.ofMul (c i))
  have evF (z) : F z = ∑ i, z i • v i := by
    conv => lhs; rw [← b.sum_repr z]
    simp only [map_sum, map_smul, F, Module.Basis.constr_basis, b, Pi.basisFun_repr]
  have evG (z) : (G z).toMul = ∏ i, c i ^ z i := by
    conv => lhs; rw [← b.sum_repr z]
    simp only [map_sum, map_smul, G, Module.Basis.constr_basis, b, Pi.basisFun_repr, toMul_sum, toMul_zsmul, cancel]
  have evH (h : (J → ℤ) →ₗ[ℤ] Additive Kˣ) (w : J → ℤ) :
      (h w).toMul = ∏ j, (h (a j)).toMul ^ w j := by
    conv => lhs; rw [← a.sum_repr w]
    simp only [a, map_sum, map_smul, Pi.basisFun_repr, toMul_sum, toMul_zsmul]
  constructor
  · rintro ⟨x,hx⟩ z hz
    let h := a.constr ℤ (fun j => Additive.ofMul (x j))
    have eq : h.comp F = G := by
      apply b.ext
      intro i
      apply Additive.toMul.injective
      rw [LinearMap.comp_apply,evH]
      simpa only [h,F,G, Module.Basis.constr_basis, cancel] using hx i
    rw [← evG,← eq,LinearMap.comp_apply,evF,hz,map_zero]
    rfl
  · intro hz
    have hk : F.rangeRestrict.ker ≤ G.ker := by
      rw [LinearMap.ker_rangeRestrict]
      intro z h
      rw [LinearMap.mem_ker,evF] at h
      apply LinearMap.mem_ker.mpr
      apply Additive.toMul.injective
      rw [evG,hz z h]
      rfl
    have hs := LinearMap.range_eq_top.mp F.range_rangeRestrict
    let H := LinearMap.liftOfSurjective hs ⟨G,hk⟩
    let _ := Intersection.injective_units K
    obtain ⟨h,hh⟩ := Module.Injective.out F.range.subtype (Submodule.injective_subtype _) H
    refine ⟨fun j => (h (a j)).toMul,fun i => ?_⟩
    rw [← evH]
    have e : h (F (b i)) = G (b i) :=
      (hh (F.rangeRestrict (b i))).trans (LinearMap.equivOfSurjective_apply hs hk)
    simpa only [F,G, Module.Basis.constr_basis, cancel] using congrArg Additive.toMul e

open MvPolynomial

/-- Binomial defining equation on the coefficient torus, with the two
monomials indexed by the positive and negative parts of the relation. -/
def sparseEquation (u : I → ℤ) : MvPolynomial I ℤ :=
  (∏ i, X i ^ (u i).toNat) - ∏ i, X i ^ (-u i).toNat

theorem sparseEquation_zero_iff (u : I → ℤ) (c : I → Kˣ) :
    aeval (fun i => (c i : K)) (sparseEquation u) = 0 ↔ ∏ i, c i ^ u i = 1 := by
  have eq (i : I) : c i ^ u i = c i ^ (u i).toNat / c i ^ (-u i).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, div_eq_mul_inv, ← zpow_sub]
    congr 1
    omega
  simp only [sparseEquation,map_sub,map_prod,map_pow,aeval_X,sub_eq_zero,eq,
    Finset.prod_div_distrib,div_eq_one]
  rw [← Units.val_inj]
  simp

/-- One primitive generator suffices, including for inseparable powers. -/
theorem sparse_resultant_iff [IsAlgClosed K] (v : I → J → ℤ) (c : I → Kˣ)
    (u : I → ℤ) (hu : ∑ i, u i • v i = 0)
    (hgen : ∀ z : I → ℤ, ∑ i, z i • v i = 0 → ∃ k : ℤ, z = k • u) :
    aeval (fun i => (c i : K)) (sparseEquation u) = 0 ↔
      ∃ x : J → Kˣ, ∀ i, ∏ j, x j ^ v i j = c i := by
  rw [sparseEquation_zero_iff,torus_relations_iff]
  refine ⟨fun h z hz => ?_,fun h => h u hu⟩
  obtain ⟨k,rfl⟩ := hgen z hz
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm k, zpow_mul, Finset.prod_zpow, h, one_zpow]

end AlgebraicLifting.Resultants
