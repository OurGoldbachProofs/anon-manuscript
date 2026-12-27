module

public import EffectiveRothLehmerAndPisot.AbelianGauss

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

open Polynomial IntermediateField

lemma abelian_conjugate_roots [Normal ℚ K] {p : ℤ[X]} (hp : Irreducible p)
    (hd : 0 < p.natDegree) {x : K} (hx : aeval x p = 0) :
    (p.map (algebraMap ℤ K)).Splits ∧
    ∀ y ∈ (p.map (algebraMap ℤ K)).roots, ∃ σ : K ≃ₐ[ℚ] K, σ x = y := by
  have hi : Irreducible (p.map (algebraMap ℤ ℚ)) :=
    (hp.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map.mp hp
  have hh : minpoly ℚ x ∣ p.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ x (by rw [aeval_map_algebraMap, hx])
  have hk := (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) x)).dvd_symm hi hh
  have hk' := Polynomial.map_dvd (algebraMap ℚ K) hk
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ K] at hk'
  have hne : (minpoly ℚ x).map (algebraMap ℚ K) ≠ 0 :=
    (Polynomial.map_eq_zero _).not.mpr (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
  refine ⟨(Normal.splits (inferInstance : Normal ℚ K) x).of_dvd hne hk', ?_⟩
  intro y hy
  have hpn : p.map (algebraMap ℤ K) ≠ 0 :=
    (Polynomial.map_injective _ (RingHom.injective_int _)).ne hp.ne_zero |>.trans_eq
      (Polynomial.map_zero _)
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _)
  have hmem := (mem_roots hne).mpr (((mem_roots hpn).mp hy).dvd hk')
  exact (mem_aroots'.mp hmem).2

theorem abelian_mahler_formula [Normal ℚ K] {p : ℤ[X]} (hp : Irreducible p)
    (hd : 0 < p.natDegree) {x : K} (hx : aeval x p = 0) :
    Real.log (p.mapMahlerMeasure (algebraMap ℤ ℂ)) =
      (p.natDegree : ℝ) * (logHeight₁ x / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hs,hc⟩ := abelian_conjugate_roots hp hd hx
  have hm := abelian_mahler_identity (hp.isPrimitive hd.ne') hs
  have he : ((p.map (algebraMap ℤ K)).roots.map mulHeight₁) =
      Multiset.replicate p.natDegree (mulHeight₁ x) := by
    have hf := hs.natDegree_eq_card_roots
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _)] at hf
    rw [hf, ← Multiset.map_const]
    apply Multiset.map_congr rfl
    intro y hy
    obtain ⟨σ,rfl⟩ := hc y hy
    have hl := abelian_height_conjugate σ x
    rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁] at hl
    apply_fun Real.exp at hl
    rw [Real.exp_log (mulHeight₁_pos _), Real.exp_log (mulHeight₁_pos _)] at hl
    exact hl
  rw [he, Multiset.prod_replicate] at hm
  apply_fun Real.log at hm
  rw [Real.log_pow, Real.log_pow, ← logHeight₁_eq_log_mulHeight₁] at hm
  have hK : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [← mul_div_assoc, eq_div_iff hK, mul_comm]
  exact hm.symm

theorem amoroso_dvornicich_measure {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 0 < n) {ζ x : F} (hz : IsPrimitiveRoot ζ n) (hx : x ∈ ℚ⟮ζ⟯)
    (h0 : x ≠ 0) (hnt : ¬ IsOfFinOrder x)
    {p : ℤ[X]} (hp : Irreducible p) (hd : 0 < p.natDegree) (hr : aeval x p = 0) :
    (5:ℝ) ^ ((1:ℝ) / 12) ≤ (5:ℝ) ^ ((p.natDegree:ℝ) / 12) ∧
      (5:ℝ) ^ ((p.natDegree:ℝ) / 12) ≤ p.mapMahlerMeasure (algebraMap ℤ ℂ) := by
  let : NeZero n := ⟨hn.ne'⟩
  let E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {n} ℚ E := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField E := IsCyclotomicExtension.numberField {n} ℚ E
  have := IsCyclotomicExtension.isGalois {n} ℚ E
  have he : aeval (⟨x,hx⟩ : E) p = 0 := by
    apply (algebraMap E F).injective
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hr
  have hl := amoroso_dvornicich_absolute hn hz hx h0 hnt
  rw [abelian_absolute_formula E hx] at hl
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by norm_num))
  · have hm : 0 < p.mapMahlerMeasure (algebraMap ℤ ℂ) := by
      apply Polynomial.mahlerMeasure_pos_of_ne_zero
      exact (Polynomial.map_injective _ (RingHom.injective_int _)).ne hp.ne_zero |>.trans_eq
        (Polynomial.map_zero _)
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5), ← Real.le_log_iff_exp_le hm,
      abelian_mahler_formula hp hd he]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) p.natDegree)]

#print axioms abelian_conjugate_roots
#print axioms abelian_mahler_formula
#print axioms amoroso_dvornicich_measure

end EffectiveRothLehmerAndPisot

