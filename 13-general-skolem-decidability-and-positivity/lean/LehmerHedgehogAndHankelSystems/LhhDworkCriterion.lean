module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

/-- Reduction of the Frobenius defect over the full ring of p-adic integers. -/
theorem integral_frobenius_defect (T : PowerSeries ℤ_[p]) :
    ∃ B : PowerSeries ℤ_[p], T ^ p - expand p hp.out.ne_zero T = p * B := by
  let F := T ^ p - expand p hp.out.ne_zero T
  have h : PowerSeries.map PadicInt.toZMod F = 0 := by
    dsimp [F]
    rw [map_sub, map_pow, map_expand, sub_eq_zero]
    simpa [ZMod.card] using
      (FiniteField.PowerSeries.expand_card (PowerSeries.map PadicInt.toZMod T)).symm
  have hd (n : ℕ) : (p : ℤ_[p]) ∣ coeff n F := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, ← coeff_map, h, map_zero]
  choose b hb using hd
  refine ⟨PowerSeries.mk b, ?_⟩
  change F = _
  ext n
  rw [coeff_natCast_mul, coeff_mk, hb]

/-- The first coefficient where two unit-normalized series may differ
is linear under powering. -/
lemma jet_power_sub {K : Type*} [CommRing K] {F T : PowerSeries K}
    (hF : constantCoeff F = 1) (hT : constantCoeff T = 1) (k n : ℕ)
    (h : ∀ i < n, coeff i F = coeff i T) :
    coeff n (F ^ k - T ^ k) = k * (coeff n F - coeff n T) := by
  obtain ⟨U, hU⟩ : X ^ n ∣ F - T :=
    X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, h i hi, sub_self]
  have hc (G : PowerSeries K) : coeff n (X ^ n * G) = constantCoeff G := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff] using coeff_X_pow_mul G n 0
  rw [← geom_sum₂_mul, ← map_sub (coeff n), hU, mul_left_comm, hc, hc]
  simp [map_sum, hF, hT]

lemma jet_expand_sub {K : Type*} [CommRing K] {F T : PowerSeries K} {n : ℕ}
    (hn : 0 < n) (h : ∀ i < n, coeff i F = coeff i T) (G : PowerSeries K) :
    coeff n ((expand p hp.out.ne_zero F - expand p hp.out.ne_zero T) * G) = 0 := by
  have hd : X ^ (n + 1) ∣ expand p hp.out.ne_zero F - expand p hp.out.ne_zero T := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, coeff_expand, coeff_expand]
    have hd' : i / p < n :=
      lt_of_le_of_lt (Nat.div_le_div_right (by omega : i ≤ n)) (Nat.div_lt_self hn hp.out.one_lt)
    rw [h _ hd', sub_self]
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hd G) n n.lt_succ_self

/-- A coefficientwise realization in the p-adic integer ring. -/
def toPadicSeries : PowerSeries ℤ_[p] →+* PowerSeries ℚ_[p] :=
  PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])

lemma coeff_toPadicSeries (T : PowerSeries ℤ_[p]) (n : ℕ) :
    coeff n (toPadicSeries p T) = ↑(coeff n T) :=
  coeff_map (algebraMap ℤ_[p] ℚ_[p]) n T

lemma constant_toPadicSeries (T : PowerSeries ℤ_[p]) :
    constantCoeff (toPadicSeries p T) = ↑(constantCoeff T) := by
  rw [← coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_toPadicSeries]

theorem dwork_lift (T : PowerSeries ℤ_[p]) (hT : constantCoeff T = 1) :
    ∃ B : PowerSeries ℤ_[p], constantCoeff B = 0 ∧
      T ^ p = expand p hp.out.ne_zero T * (1 + p * B) := by
  obtain ⟨A, hA⟩ := integral_frobenius_defect p T
  have hu : IsUnit (expand p hp.out.ne_zero T) :=
    isUnit_iff_constantCoeff.mpr (by simp [hT])
  obtain ⟨B, hB⟩ := hu.dvd (a := A)
  have he : T ^ p = expand p hp.out.ne_zero T * (1 + p * B) := by
    rw [sub_eq_iff_eq_add.mp hA, hB]
    ring
  refine ⟨B, ?_, he⟩
  have h := congrArg constantCoeff he
  have hp' : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simpa [hT, hp', eq_comm] using h

lemma toPadicSeries_expand (T : PowerSeries ℤ_[p]) :
    toPadicSeries p (expand p hp.out.ne_zero T) =
      expand p hp.out.ne_zero (toPadicSeries p T) :=
  map_expand p hp.out.ne_zero _ T

lemma dwork_compare {F T : PowerSeries ℚ_[p]} {B A : PowerSeries ℤ_[p]}
    (hF : constantCoeff F = 1) (hT : constantCoeff T = 1)
    (h : F ^ p = expand p hp.out.ne_zero F * (1 + p * toPadicSeries p B))
    (j : T ^ p = expand p hp.out.ne_zero T * (1 + p * toPadicSeries p A))
    {n : ℕ} (hn : 0 < n) (ht : ∀ i < n, coeff i F = coeff i T) :
    coeff n F - coeff n T = coeff n (expand p hp.out.ne_zero T * toPadicSeries p (B - A)) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)
  rw [← jet_power_sub hF hT p n ht, h, j, ← coeff_natCast_mul]
  let V := 1 + p * toPadicSeries p B
  have hx := jet_expand_sub p hn ht V
  rw [sub_mul, map_sub, sub_eq_zero] at hx
  rw [map_sub, hx, ← map_sub]
  congr 1
  dsimp [V]
  rw [map_sub]
  ring

/-- Dieudonné–Dwork criterion. The quotient is expressed by multiplying through
by its denominator, which has constant coefficient one. -/
theorem dieudonne_dwork (F : PowerSeries ℚ_[p]) (hF : constantCoeff F = 1) :
    (∃ T : PowerSeries ℤ_[p], F = toPadicSeries p T) ↔
      ∃ B : PowerSeries ℤ_[p], constantCoeff B = 0 ∧
        F ^ p = expand p hp.out.ne_zero F * (1 + p * toPadicSeries p B) := by
  constructor
  · rintro ⟨T, rfl⟩
    rw [constant_toPadicSeries] at hF
    obtain ⟨B, hB, h⟩ := dwork_lift p T (PadicInt.coe_inj.mp hF)
    refine ⟨B, hB, ?_⟩
    rw [← map_pow, h, map_mul, toPadicSeries_expand, map_add, map_one, map_mul, map_natCast]
  rintro ⟨B, _, h⟩
  have hi (n : ℕ) : ∃ a : ℤ_[p], coeff n F = ↑a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · exact ⟨1, by rw [hn, coeff_zero_eq_constantCoeff, hF, PadicInt.coe_one]⟩
      let T : PowerSeries ℤ_[p] :=
        PowerSeries.mk fun i => if h' : i < n then (ih i h').choose else 0
      have ht (i : ℕ) (hi : i < n) : coeff i F = coeff i (toPadicSeries p T) := by
        rw [coeff_toPadicSeries, coeff_mk, dite_eq_left hi]
        exact (ih i hi).choose_spec
      have hT := (ht 0 (Nat.pos_of_ne_zero hn)).symm
      rw [coeff_zero_eq_constantCoeff, hF] at hT
      obtain ⟨A, _, hA⟩ := dwork_lift p T
        (PadicInt.coe_inj.mp ((constant_toPadicSeries p T).symm.trans hT))
      have j := congrArg (toPadicSeries p) hA
      rw [map_pow, map_mul, toPadicSeries_expand, map_add, map_one, map_mul, map_natCast] at j
      have hc := dwork_compare p hF hT h j (Nat.pos_of_ne_zero hn) ht
      rw [← toPadicSeries_expand, ← map_mul, coeff_toPadicSeries, coeff_toPadicSeries] at hc
      refine ⟨coeff n (expand p hp.out.ne_zero T * (B - A)) + coeff n T, ?_⟩
      rw [PadicInt.coe_add, sub_eq_iff_eq_add.mp hc]
  choose a ha using hi
  refine ⟨PowerSeries.mk a, ?_⟩
  ext n
  rw [coeff_toPadicSeries, coeff_mk, ha]

#print axioms integral_frobenius_defect
#print axioms jet_power_sub
#print axioms jet_expand_sub
#print axioms coeff_toPadicSeries
#print axioms constant_toPadicSeries
#print axioms dwork_lift
#print axioms toPadicSeries_expand
#print axioms dwork_compare
#print axioms dieudonne_dwork

end
end LehmerHedgehogAndHankelSystems

