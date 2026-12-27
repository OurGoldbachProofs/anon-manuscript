module
public import LehmerHedgehogAndHankelSystems.LhhReciprocal
public import LehmerHedgehogAndHankelSystems.LhhDworkThreshold
public import LehmerHedgehogAndHankelSystems.LhhParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma cubic_irreducible_gap {m : ℕ} (hm : 0 < m) {P R : ℤ[X]} (hr : R.natDegree < m*3)
    (he : P = (X^m + 1)^3 + 9*R) (hi : Irreducible P) : 16/5 < measure P := by
  apply cubic_uniform hm hr he
  intro z hz h
  have hp : P.Monic ∧ P.natDegree = m*3 := by
    have e := family_degree hm hr
    norm_num at e
    rw [he]
    exact e
  have hint : IsIntegral ℤ z := ⟨P,hp.1,hz⟩
  have hv := (minpoly.irreducible hint).associated_of_dvd hi
    (minpoly.isIntegrallyClosed_dvd hint hz)
  have hu : aeval z (X^m + C 1 : ℤ[X]) = 0 := by rw [_root_.map_add, aeval_X_pow, C_1, map_one, h]
  have hdiv := hv.symm.dvd.trans (minpoly.isIntegrallyClosed_dvd hint hu)
  have hle := natDegree_le_of_dvd hdiv (monic_X_pow_add_C _ hm.ne').ne_zero
  rw [hp.2, natDegree_X_pow_add_C] at hle
  omega

lemma liftFamily_gap (k : ℕ) (b : ℤ) : 16/5 < measure (liftFamily (3^k) b) :=
  cubic_irreducible_gap (by positivity) (liftTail_degree (by positivity) b)
    (liftFamily_form _ b) (liftFamily_irreducible k b)

lemma liftFamily_linear (t : ℕ) (ht : 0 < t) (b : ℤ) : (liftFamily t b).coeff 1 = 18*b := by
  simp only [liftFamily, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one,
    ite_eq_right (show 1 ≠ 6*t by omega), ite_eq_right (show 1 ≠ 2*t by omega),
    ite_eq_right (show 1 ≠ 4*t by omega), ite_eq_right (show 1 ≠ 3*t by omega),
    ite_eq_right (show 1 ≠ 6*t-1 by omega)]
  norm_num

lemma liftFamily_excess (t : ℕ) (b : ℤ) :
    (3 : ℤ[X])^2 ∣ (liftFamily t b)^3 - expand ℤ 3 (liftFamily t b) := by
  have e := frobenius_excess (by decide : Nat.Prime 3) (P := liftFamily t b)
    (Q := X^(2*t)+1) (by refine ⟨liftTail t b, ?_⟩; rw [liftFamily_form]; norm_num)
  exact e

lemma liftFamily_integral_root (k : ℕ) (b : ℤ) :
    ∃ F : PowerSeries ℤ, PowerSeries.constantCoeff F = 1 ∧
      F^3 * PowerSeries.expand 3 (by decide) (liftFamily (3^k) b : PowerSeries ℤ) =
        (liftFamily (3^k) b : PowerSeries ℤ)^3 := by
  have hc : (liftFamily (3^k) b).coeff 0 = 1 := by
    rw [← liftFamily_symmetry (by positivity : 0 < 3^k) b, coeff_zero_reverse]
    exact (liftFamily_data (by positivity) b).1.leadingCoeff
  apply (polynomial_frobenius_root_iff 3 hc).mpr
  apply (excess_iff (by decide : Nat.Prime 3) hc).mp
  exact liftFamily_excess _ _

lemma measure_wandering {P : ℤ[X]} (hm : P.Monic) (h : 1 < measure P) :
    HasWanderingRoot P := by
  have hz : ∃ z ∈ P.aroots ℂ, 1 < ‖z‖ := by
    by_contra! he
    have hu : ((P.aroots ℂ).map fun z => max 1 ‖z‖) = (P.aroots ℂ).map (fun _ => (1 : ℝ)) :=
      Multiset.map_congr rfl (fun z hz => max_eq_left (he z hz))
    rw [measure, mapMahlerMeasure_eq, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (hm.map _).leadingCoeff, norm_one, one_mul] at h
    change 1 < ((P.aroots ℂ).map fun z => max 1 ‖z‖).prod at h
    rw [hu, Multiset.prod_map_one] at h
    exact lt_irrefl _ h
  obtain ⟨z,hz,hz'⟩ := hz
  refine ⟨z,(mem_aroots.mp hz).2, norm_pos_iff.mp (zero_lt_one.trans hz'), ?_⟩
  intro n hn e
  have h' := one_lt_pow₀ hz' hn.ne'
  rw [← norm_pow, e, norm_one] at h'
  exact lt_irrefl _ h'

theorem liftFamily_minors (k : ℕ) {b : ℤ} (hb : b ≠ 0) :
    ∃ f : PowerSeries ℤ, IsDimitrovSeries (liftFamily (3^k) b) f ∧
      ∀ r : ℕ, ∃ N ≥ r, 1 ≤ |(hankel N f).det| := by
  have ht : 0 < 3^k := by positivity
  have hm := (liftFamily_data ht b).1
  have hc : (liftFamily (3^k) b).coeff 0 = 1 := by
    rw [← liftFamily_symmetry ht b, coeff_zero_reverse]
    exact hm.leadingCoeff
  have hu : (liftFamily (3^k) b).comp (-X) ≠ liftFamily (3^k) b := by
    intro e
    have h := twist_coeff (liftFamily (3^k) b) 1
    rw [e, liftFamily_linear _ ht] at h
    simp only [pow_one, mul_neg_one] at h
    omega
  obtain ⟨f,hf,_⟩ := dimitrov_series hc
  exact ⟨f,hf,dimitrov_hankel hc (liftFamily_irreducible k b) hu
    (measure_wandering hm (lt_trans (by norm_num) (liftFamily_gap k b))) hf⟩

#print axioms cubic_irreducible_gap
#print axioms liftFamily_gap
#print axioms liftFamily_linear
#print axioms liftFamily_excess
#print axioms liftFamily_integral_root
#print axioms measure_wandering
#print axioms liftFamily_minors

end LehmerHedgehogAndHankelSystems

