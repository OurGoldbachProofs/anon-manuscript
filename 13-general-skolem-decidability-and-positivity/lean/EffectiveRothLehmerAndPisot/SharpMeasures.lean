module
public import EffectiveRothLehmerAndPisot.SalemInterval
public import EffectiveRothLehmerAndPisot.UnitDisk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real Polynomial
open scoped goldenRatio

lemma measure_sandwich {P : ℤ[X]} (hm : P.Monic) {z : ℂ}
    (hz : aeval z P = 0) (hmz : P.mapMahlerMeasure (algebraMap ℤ ℂ) = ‖z‖) :
    IsIntegral ℤ z ∧ measureOf z = ‖z‖ := by
  have hi : IsIntegral ℤ z := ⟨P,hm,hz⟩
  refine ⟨hi,le_antisymm ?_ ?_⟩
  · obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd hi hz
    have h : Q ≠ 0 := by
      intro he
      exact hm.ne_zero (by rw [hQ,he,mul_zero])
    rw [← hmz, hQ, mapMahlerMeasure_mul]
    exact le_mul_of_one_le_right (mapMahlerMeasure_nonneg _ _) (one_le_mahlerMeasure_of_ne_zero h)
  · let R := (minpoly ℤ z).map (algebraMap ℤ ℂ)
    have hr : R.Monic := (minpoly.monic hi).map _
    have hz' : R.eval z = 0 := by rw [show R = _ by rfl, eval_map_algebraMap, minpoly.aeval]
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show R.IsRoot z from hz')
    have hqm := (monic_X_sub_C z).of_mul_monic_left (hQ ▸ hr : ((X-C z)*Q).Monic)
    have h : 1 ≤ Q.mahlerMeasure := one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
      (by rw [hqm.leadingCoeff, norm_one])
    change ‖z‖ ≤ R.mahlerMeasure
    rw [hQ, mahlerMeasure_mul, mahlerMeasure_X_sub_C]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) h)

theorem lehmer_wall : ∃ z : ℂ, IsIntegral ℤ z ∧ z ≠ 0 ∧
    (¬ ∃ n : ℕ, 0 < n ∧ z ^ n = 1) ∧
    11762808182/10^10 < measureOf z ∧ measureOf z < 11762808183/10^10 ∧ measureOf z < 6/5 := by
  obtain ⟨r,hl,hu,hm,he⟩ := salem_interval
  have hp : 0 < r := by linarith
  have hn : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real, norm_eq_abs, abs_of_pos hp]
  have mon : salemTen.Monic := by unfold salemTen; monicity!
  obtain ⟨hi,hz⟩ := measure_sandwich mon he (hm.trans hn.symm)
  have h₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [hn] at hz
  refine ⟨r,hi,h₀,?_,by linarith,by linarith,by linarith⟩
  rw [← kronecker_iff hi h₀]
  linarith

theorem golden_sharp :
    IsIntegral ℤ (φ:ℂ) ∧ (minpoly ℤ (φ:ℂ)).natDegree = 2 ∧
    (∀ z ∈ (minpoly ℤ (φ:ℂ)).aroots ℂ, ∃ x : ℝ, z = x) ∧
    measureOf (φ:ℂ) = φ := by
  let P := (X^2 - X - 1 : ℤ[X])
  have hm : P.Monic := by unfold P; monicity!
  have ha : aeval (φ:ℂ) P = 0 := by
    have h : (φ:ℂ)^2 = (φ:ℂ)+1 := by exact_mod_cast goldenRatio_sq
    simp only [P,map_sub,map_pow,aeval_X,map_one,h,add_sub_cancel_left,sub_self]
  have hi : IsIntegral ℤ (φ:ℂ) := ⟨P,hm,ha⟩
  have he : minpoly ℤ (φ:ℂ) = P := eq_of_monic_of_associated (minpoly.monic hi) hm
    ((minpoly.irreducible hi).associated_of_dvd
      (X_pow_sub_X_sub_one_irreducible (by decide : (2:ℕ) ≠ 1))
      (minpoly.isIntegrallyClosed_dvd hi ha))
  have hf : P.map (algebraMap ℤ ℂ) = (X-C (φ:ℂ))*(X-C (ψ:ℂ)) := by
    have a : (φ:ℂ) + (ψ:ℂ) = 1 := by exact_mod_cast goldenRatio_add_goldenConj
    have b : (φ:ℂ) * (ψ:ℂ) = -1 := by exact_mod_cast goldenRatio_mul_goldenConj
    have a' : C (φ:ℂ) + C (ψ:ℂ) = 1 := by rw [← map_add,a,map_one]
    have b' : C (φ:ℂ) * C (ψ:ℂ) = -1 := by rw [← map_mul,b,map_neg,map_one]
    simp only [P,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,map_X]
    linear_combination X * a' - b'
  refine ⟨hi,by rw [he]; unfold P; compute_degree!,?_,?_⟩
  · intro z hz
    rw [he,mem_aroots,← eval_map_algebraMap,hf] at hz
    simp only [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at hz
    exact hz.2.elim (fun h => ⟨φ,h⟩) (fun h => ⟨ψ,h⟩)
  · have h : |ψ| ≤ 1 := by rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]
    rw [measureOf,he,hf,mahlerMeasure_mul,mahlerMeasure_X_sub_C,mahlerMeasure_X_sub_C,
      Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs,abs_of_pos goldenRatio_pos,
      max_eq_left h,max_eq_right one_lt_goldenRatio.le,mul_one]

#print axioms measure_sandwich
#print axioms lehmer_wall
#print axioms golden_sharp

end EffectiveRothLehmerAndPisot
