module

public import EffectiveRothLehmerAndPisot.AbelianAbsolute

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

open Polynomial

lemma abelian_gauss_linear (v : FinitePlace K) (a : K) :
    gaussNorm v.val 1 (X - C a) = max (v a) 1 := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm v.val 1 (X - C a)
    rw [hi, one_pow, mul_one, coeff_sub, coeff_X, coeff_C]
    by_cases h : i = 0
    · simp [h, v.val.map_neg, FinitePlace.coe_apply]
    by_cases h' : i = 1
    · simp [h']
    simp [h, Ne.symm h', le_trans zero_le_one (le_max_right (v a) 1)]
  · apply max_le
    · have hh := le_gaussNorm v.val (X - C a) (show (0:ℝ) ≤ 1 by norm_num) 0
      rw [coeff_sub, coeff_X, coeff_C] at hh
      simp [v.val.map_neg] at hh
      exact hh
    · have hh := le_gaussNorm v.val (X - C a) (show (0:ℝ) ≤ 1 by norm_num) 1
      rw [coeff_sub, coeff_X, coeff_C] at hh
      simpa using hh

lemma abelian_gauss_primitive (v : FinitePlace K) {p : ℤ[X]} (hp : p.IsPrimitive) :
    gaussNorm v.val 1 (p.map (algebraMap ℤ K)) = 1 := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm v.val 1 (p.map (algebraMap ℤ K))
    rw [hi, one_pow, mul_one, coeff_map, IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
    change v (algebraMap (𝓞 K) K _) ≤ 1
    rw [← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one K _ _
  · have hnc := Ideal.comap_ne_top (algebraMap ℤ (𝓞 K)) v.maximalIdeal.isPrime.ne_top
    by_contra! h
    apply hnc
    rw [← top_le_iff, ← (isPrimitive_iff_contentIdeal_eq_top p).mp hp, contentIdeal, Ideal.span_le]
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp ha
    have he := (le_gaussNorm v.val (p.map (algebraMap ℤ K)) zero_le_one i).trans_lt h
    rw [one_pow,mul_one,coeff_map] at he
    apply (FinitePlace.norm_lt_one_iff_mem K _ _).mp
    rw [v.norm_embedding_eq]
    rw [IsScalarTower.algebraMap_apply ℤ (𝓞 K) K] at he
    exact he

lemma abelian_gauss_factor (v : FinitePlace K) (s : Multiset K) :
    gaussNorm v.val 1 (s.map fun x => X - C x).prod =
      (s.map fun x => max (v x) 1).prod := by
  have hv : IsNonarchimedean v.val := v.add_le
  induction s using Multiset.induction_on with
  | empty =>
    simpa using (gaussNorm_C v.val 1 (1:K))
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      gaussNorm_mul hv zero_lt_one, ih, abelian_gauss_linear]

lemma abelian_gauss_product (v : FinitePlace K) {p : ℤ[X]} (hp : p.IsPrimitive)
    (hs : (p.map (algebraMap ℤ K)).Splits) :
    v (p.map (algebraMap ℤ K)).leadingCoeff *
      ((p.map (algebraMap ℤ K)).roots.map fun x => max (v x) 1).prod = 1 := by
  have hv : IsNonarchimedean v.val := v.add_le
  have h := abelian_gauss_primitive v hp
  rw [hs.eq_prod_roots, gaussNorm_mul hv zero_lt_one, gaussNorm_C, abelian_gauss_factor] at h
  exact h

lemma abelian_arch_mahler {K : Type*} [Field K] (v : InfinitePlace K) {p : ℤ[X]}
    (hs : (p.map (algebraMap ℤ K)).Splits) :
    v (p.map (algebraMap ℤ K)).leadingCoeff *
      ((p.map (algebraMap ℤ K)).roots.map fun x => max (v x) 1).prod =
        p.mapMahlerMeasure (algebraMap ℤ ℂ) := by
  have hm : p.map (algebraMap ℤ ℂ) = (p.map (algebraMap ℤ K)).map v.embedding := by
    rw [Polynomial.map_map, RingHom.ext_int (v.embedding.comp _) (algebraMap ℤ ℂ)]
  conv_rhs =>
    rw [mapMahlerMeasure_eq, hm, hs.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_multiset_prod, mahlerMeasure_mul, mahlerMeasure_const,
      prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map, Multiset.map_map]
  simp [Function.comp_def, Polynomial.map_X, Polynomial.map_C, mahlerMeasure_X_sub_C,
    InfinitePlace.norm_embedding_eq, max_comm]

lemma abelian_support (s : Multiset K) :
    (fun v : FinitePlace K => (s.map fun x => max (v x) 1).prod).HasFiniteMulSupport := by
  induction s using Multiset.induction_on with
  | empty => simpa using (Function.hasFiniteMulSupport_one (α := FinitePlace K) (M := ℝ))
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rcases eq_or_ne a 0 with rfl|ha
    · simpa using ih
    exact ((FinitePlace.hasFiniteMulSupport ha).max Function.hasFiniteMulSupport_one).mul ih

lemma abelian_joint_height (s : Multiset K) :
    (∏ v : InfinitePlace K, (s.map fun x => max (v x) 1).prod ^ v.mult) *
    (∏ᶠ v : FinitePlace K, (s.map fun x => max (v x) 1).prod) =
    (s.map mulHeight₁).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow, Finset.prod_mul_distrib]
    have ha : (fun v : FinitePlace K => max (v a) 1).HasFiniteMulSupport := by
      simpa using abelian_support ({a} : Multiset K)
    rw [finprod_mul_distrib ha (abelian_support s), mul_mul_mul_comm, ih,
      NumberField.mulHeight₁_eq]

theorem abelian_mahler_identity {p : ℤ[X]} (hp : p.IsPrimitive)
    (hs : (p.map (algebraMap ℤ K)).Splits) :
    ((p.map (algebraMap ℤ K)).roots.map mulHeight₁).prod =
      p.mapMahlerMeasure (algebraMap ℤ ℂ) ^ Module.finrank ℚ K := by
  let f := p.map (algebraMap ℤ K)
  have hc : f.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    exact (Polynomial.map_injective _ (RingHom.injective_int _)).ne hp.ne_zero |>.trans_eq
      (Polynomial.map_zero _)
  have hv : (∏ v : InfinitePlace K, (v f.leadingCoeff *
      (f.roots.map fun x => max (v x) 1).prod) ^ v.mult) =
      p.mapMahlerMeasure (algebraMap ℤ ℂ) ^ Module.finrank ℚ K := by
    dsimp only [f]
    simp_rw [abelian_arch_mahler _ hs, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hf : (∏ᶠ v : FinitePlace K, v f.leadingCoeff *
      (f.roots.map fun x => max (v x) 1).prod) = 1 :=
    finprod_eq_one_of_forall_eq_one (fun v => abelian_gauss_product v hp hs)
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc) (abelian_support f.roots)] at hf
  simp only [mul_pow, Finset.prod_mul_distrib] at hv
  have hu := congrArg₂ (· * ·) hv hf
  rw [mul_mul_mul_comm, NumberField.prod_abs_eq_one hc, one_mul, mul_one, abelian_joint_height] at hu
  exact hu

#print axioms abelian_gauss_linear
#print axioms abelian_gauss_primitive
#print axioms abelian_gauss_factor
#print axioms abelian_gauss_product
#print axioms abelian_arch_mahler
#print axioms abelian_support
#print axioms abelian_joint_height
#print axioms abelian_mahler_identity

end EffectiveRothLehmerAndPisot

