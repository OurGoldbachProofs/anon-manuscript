module
public import LehmerHedgehogAndHankelSystems.LhhRadical
public import LehmerHedgehogAndHankelSystems.LhhHankelBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

noncomputable def lehmerTen : ℤ[X] :=
  X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1

noncomputable def lehmerTwice : ℤ[X] :=
  X^10 - X^9 - X^7 + X^6 - X^5 + X^4 - X^3 - X + 1

noncomputable def lehmerFourfold : ℤ[X] :=
  X^10 - X^9 - X^7 - 3*X^6 - X^5 - 3*X^4 - X^3 - X + 1

set_option maxHeartbeats 800000 in
theorem lehmer_first : graeffe lehmerTen = lehmerTwice := by
  apply expand_injective (by decide : 0 < 2)
  rw [graeffe_spec]
  simp only [lehmerTen, lehmerTwice, add_comp, sub_comp, one_comp, pow_comp, X_comp,
    _root_.map_add, _root_.map_sub, _root_.map_pow, _root_.map_one, expand_X]
  ring

set_option maxHeartbeats 800000 in
theorem lehmer_second : graeffe lehmerTwice = lehmerFourfold := by
  apply expand_injective (by decide : 0 < 2)
  rw [graeffe_spec]
  simp only [lehmerTwice, lehmerFourfold, add_comp, sub_comp, one_comp, pow_comp, X_comp,
    _root_.map_add, _root_.map_sub, _root_.map_pow, _root_.map_one, _root_.map_mul, map_ofNat,
    expand_X]
  ring

theorem lehmer_negative :
    aeval (3/2 : ℝ) (radicand lehmerTen) = -438196391/1048576 := by
  rw [radicand, lehmer_first, lehmer_second]
  norm_num [lehmerTwice, lehmerFourfold, map_ofNat]

/-- A single strict negative value suffices. The neighborhood argument
also covers a denominator vanishing at the evaluation point. -/
theorem negative_radicand {P : ℤ[X]} {t : ℝ} (h : aeval t (radicand P) < 0)
    {f : PowerSeries ℤ} (hf : IsDimitrovSeries P f) : ¬IsRational f := by
  classical
  rintro ⟨Q,A,hQ,he⟩
  have e : A^2 = Q^2 * radicand P := by
    apply Polynomial.coe_inj.mp
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, ← he, mul_pow, hf.2]
  have hs : {x : ℝ | aeval x (radicand P) < 0} ∈ nhds t :=
    (isOpen_lt (radicand P).continuous_aeval continuous_const).mem_nhds h
  obtain ⟨x,hx,hx'⟩ := (infinite_of_mem_nhds t hs).exists_notMem_finset (Q.aroots ℝ).toFinset
  have hn : aeval x Q ≠ 0 := fun hz => hx' (Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hQ,hz⟩))
  have he' := congrArg (aeval x) e
  rw [_root_.map_pow, _root_.map_mul, _root_.map_pow] at he'
  exact (sq_nonneg (aeval x A)).not_gt
    (he'.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) hx))

theorem lehmer_frequent_minor {f : PowerSeries ℤ} (hf : IsDimitrovSeries lehmerTen f)
    (r : ℕ) : ∃ N ≥ r, 1 ≤ |(hankel N f).det| := by
  have hn := negative_radicand (lehmer_negative.trans_lt (by norm_num)) hf
  obtain ⟨N,hr,h⟩ := hankel_nonzero_often hn r
  exact ⟨N,hr,hankel_int_lower h⟩

theorem lehmer_integer_series : ∃! f, IsDimitrovSeries lehmerTen f := by
  apply dimitrov_series
  simp [lehmerTen]

theorem lehmer_no_budget {f : PowerSeries ℤ} (hf : IsDimitrovSeries lehmerTen f) :
    ¬Budget (PowerSeries.map (Int.castRingHom ℚ) f) := by
  rw [budget_iff, kronecker_iff]
  rintro ⟨r,hr⟩
  obtain ⟨N,hN,hd⟩ := lehmer_frequent_minor hf r
  have he := hr N hN
  rw [← map_hankel_det, Int.coe_castRingHom, Int.cast_eq_zero] at he
  rw [he,abs_zero] at hd
  omega

/-- Midpoint of the two power transforms. -/
noncomputable def lehmerMid : ℤ[X] :=
  X^10 - X^9 - X^7 - X^6 - X^5 - X^4 - X^3 - X + 1

set_option maxHeartbeats 800000 in
theorem lehmer_residual : radicand lehmerTen - lehmerMid^2 =
    X^8 * (-4 * (1 + X^2)^2) := by
  rw [radicand, lehmer_first, lehmer_second]
  unfold lehmerTwice lehmerFourfold lehmerMid
  ring

theorem lehmer_prefix {f : PowerSeries ℤ} (hf : IsDimitrovSeries lehmerTen f)
    {i : ℕ} (hi : i < 8) : PowerSeries.coeff i f = lehmerMid.coeff i := by
  let T : PowerSeries ℤ := ↑lehmerMid
  have ht : PowerSeries.constantCoeff T = 1 := by
    unfold T
    rw [Polynomial.constantCoeff_coe]
    simp [lehmerMid]
  have hu : ¬ PowerSeries.X ∣ f + T := by
    rw [PowerSeries.X_dvd_iff, _root_.map_add, ht, hf.1]
    norm_num
  have hd : PowerSeries.X^8 ∣ (f + T)*(f - T) := by
    refine ⟨(((-4 * (1 + X^2)^2) : ℤ[X]) : PowerSeries ℤ), ?_⟩
    rw [← sq_sub_sq, hf.2]
    unfold T
    rw [← Polynomial.coe_pow, ← Polynomial.coe_sub, lehmer_residual,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  have he := (PowerSeries.X_pow_dvd_iff.mp (PowerSeries.prime_X.pow_dvd_of_dvd_mul_left 8 hu hd)) i hi
  rw [map_sub, sub_eq_zero] at he
  exact he.trans (Polynomial.coeff_coe lehmerMid i)

set_option maxHeartbeats 1000000 in
theorem lehmer_early_hankel {f : PowerSeries ℤ} (hf : IsDimitrovSeries lehmerTen f) :
    (hankel 1 f).det = -1 ∧ (hankel 2 f).det = 0 ∧ (hankel 3 f).det = 1 := by
  have he : ∀ n < 8, PowerSeries.coeff n f = if n = 0 then 1 else if n = 2 then 0 else -1 := by
    intro n hn
    rw [lehmer_prefix hf hn]
    interval_cases n <;> norm_num [lehmerMid, coeff_X_pow, coeff_X, coeff_one]
  have h1 : hankel 1 f = !![1,-1; -1,0] := by
    ext i j
    change PowerSeries.coeff (i.val+j.val) f = _
    rw [he _ (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  have h2 : hankel 2 f = !![1,-1,0; -1,0,-1; 0,-1,-1] := by
    ext i j
    change PowerSeries.coeff (i.val+j.val) f = _
    rw [he _ (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  have h3 : hankel 3 f = !![1,-1,0,-1; -1,0,-1,-1; 0,-1,-1,-1; -1,-1,-1,-1] := by
    ext i j
    change PowerSeries.coeff (i.val+j.val) f = _
    rw [he _ (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  rw [h1,h2,h3,Matrix.det_fin_two,Matrix.det_fin_three,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Matrix.det_fin_three]
  decide

#print axioms lehmer_first
#print axioms lehmer_second
#print axioms lehmer_negative
#print axioms negative_radicand
#print axioms lehmer_frequent_minor
#print axioms lehmer_integer_series
#print axioms lehmer_no_budget
#print axioms lehmer_residual
#print axioms lehmer_prefix
#print axioms lehmer_early_hankel

end LehmerHedgehogAndHankelSystems
