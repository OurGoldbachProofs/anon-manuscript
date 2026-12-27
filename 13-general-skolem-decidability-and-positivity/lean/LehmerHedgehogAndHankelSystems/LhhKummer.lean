module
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

lemma congruence_root {p : ℕ} (hp : p.Prime) {P Q : PowerSeries ℤ}
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1)
    (he : (p : PowerSeries ℤ)^2 ∣ P - Q^p) :
    ∃ f : PowerSeries ℤ, PowerSeries.constantCoeff f = 1 ∧ f^p = P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,hA⟩ := he
  have hu : IsUnit Q := PowerSeries.isUnit_iff_constantCoeff.mpr (hQ ▸ isUnit_one)
  obtain ⟨B,hB⟩ := (hu.pow p).dvd (a := A)
  have hb : PowerSeries.constantCoeff B = 0 := by
    have hc := congrArg PowerSeries.constantCoeff hA
    rw [hB, map_sub, map_pow, hP, hQ, one_pow, sub_self, map_mul, map_pow, map_natCast,
      map_mul, map_pow, hQ, one_pow, one_mul] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  obtain ⟨U,hu0,hU⟩ := integral_p_root_of_square p hb
  refine ⟨Q*U, by rw [map_mul, hQ, hu0, one_mul], ?_⟩
  rw [mul_pow, sub_eq_iff_eq_add.mp hU, sub_eq_iff_eq_add.mp hA, hB]
  ring

lemma prime_radical_descent {P D W : ℤ[X]} (hi : Irreducible P)
    (hdeg : 0 < P.natDegree) {p : ℕ} (hp : 1 < p)
    (hd : D ≠ 0) (he : W^p = D^p * P) : False := by
  have dw : P ∣ W := hi.prime.dvd_of_dvd_pow (n := p) (he.symm ▸ dvd_mul_left P (D^p))
  obtain ⟨A,rfl⟩ := dw
  have hh : D^p = P^(p-1) * A^p := by
    apply mul_right_cancel₀ hi.ne_zero
    rw [← he, mul_pow, mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have dd : P ∣ D := hi.prime.dvd_of_dvd_pow (n := p) (by
    rw [hh]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : p-1 ≠ 0)) _)
  obtain ⟨B, rfl⟩ := dd
  have hb : B ≠ 0 := right_ne_zero_of_mul hd
  have hlt : B.natDegree < (P*B).natDegree := by
    rw [natDegree_mul hi.ne_zero hb]
    omega
  apply prime_radical_descent hi hdeg hp hb (W := A)
  apply mul_left_cancel₀ (pow_ne_zero p hi.ne_zero)
  rw [mul_pow, mul_pow, mul_assoc] at he
  exact he
termination_by D.natDegree

theorem irreducible_radical {P : ℤ[X]} (h0 : P.coeff 0 = 1) (hi : Irreducible P)
    {p : ℕ} (hp : 1 < p) {f : PowerSeries ℤ} (he : f^p = (P : PowerSeries ℤ)) :
    ¬ IsRational f := by
  rintro ⟨D,W,hd,h⟩
  apply prime_radical_descent hi (normalized_degree h0 hi) hp hd (W := W)
  apply Polynomial.coe_inj.mp
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, ← h, mul_pow, he]

/-- Remove the redundant expanded variable before choosing the radial cuts. -/
theorem excess_radical {p : ℕ} (hp : p.Prime) {P : ℤ[X]} (h0 : P.coeff 0 = 1)
    (he : (p : ℤ[X])^2 ∣ P^p - expand ℤ p P) :
    ∃ f : PowerSeries ℤ, PowerSeries.constantCoeff f = 1 ∧ f^p = (P : PowerSeries ℤ) := by
  have hd := (polynomial_square_dvd p _).mpr ((excess_iff hp h0).mp he)
  rw [Polynomial.coe_sub, Polynomial.coe_pow] at hd
  refine congruence_root hp ?_ ?_ hd
  · rw [constantCoeff_coe, h0]
  · rw [constantCoeff_coe, coeff_contract hp.ne_zero, zero_mul, h0]

theorem excess_root_iff {p : ℕ} (hp : p.Prime) {P : ℤ[X]} (h0 : P.coeff 0 = 1) :
    (p : ℤ[X])^2 ∣ P^p - expand ℤ p P ↔
      ∃ f : PowerSeries ℤ, PowerSeries.constantCoeff f = 1 ∧ f^p = (P : PowerSeries ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨excess_radical hp h0, ?_⟩
  rintro ⟨f,_,hf⟩
  obtain ⟨A,hA⟩ := frobenius_difference p f
  have h := twice_divisible hp A (PowerSeries.expand p hp.ne_zero f)
  rw [← hA, sub_add_cancel, ← map_pow, hf] at h
  have he : PowerSeries.expand p hp.ne_zero (P : PowerSeries ℤ) =
      (expand ℤ p P : PowerSeries ℤ) := by
    ext n
    rw [PowerSeries.coeff_expand, coeff_coe, coeff_coe, coeff_expand hp.pos]
  rwa [he, ← coe_pow, ← coe_sub, polynomial_square_dvd] at h

theorem excess_minors {p : ℕ} (hp : p.Prime) {P : ℤ[X]} (h0 : P.coeff 0 = 1)
    (hi : Irreducible P) (he : (p : ℤ[X])^2 ∣ P^p - expand ℤ p P) :
    ∃ f : PowerSeries ℤ, PowerSeries.constantCoeff f = 1 ∧ f^p = (P : PowerSeries ℤ) ∧
      ∀ r : ℕ, ∃ N ≥ r, 1 ≤ |(hankel N f).det| := by
  obtain ⟨f,hf,h⟩ := excess_radical hp h0 he
  refine ⟨f,hf,h, fun r => ?_⟩
  obtain ⟨N,hn,hd⟩ := hankel_nonzero_often (irreducible_radical h0 hi hp.one_lt h) r
  exact ⟨N,hn,hankel_int_lower hd⟩

#print axioms congruence_root
#print axioms prime_radical_descent
#print axioms irreducible_radical
#print axioms excess_radical
#print axioms excess_root_iff
#print axioms excess_minors

end LehmerHedgehogAndHankelSystems

