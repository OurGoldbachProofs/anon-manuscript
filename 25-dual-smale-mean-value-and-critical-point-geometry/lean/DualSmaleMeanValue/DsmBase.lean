module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

structure Normal (P : ℂ[X]) (d : ℕ) : Prop where
  deg : P.natDegree = d
  zero : P.eval 0 = 0
  unit : P.derivative.eval 0 = 1

def Crit (P : ℂ[X]) (z : ℂ) : Prop := P.derivative.eval z = 0

def Large (P : ℂ[X]) (d : ℕ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ Crit P z ∧ 1 / (d : ℝ) < ‖P.eval z / z‖

def model (d : ℕ) (c : ℂ) : ℂ[X] :=
  C ((d * c)⁻¹) * (1 - (1 - C c * X) ^ d)

def Sharp (P : ℂ[X]) (d : ℕ) : Prop :=
  Large P d ∨ ∃ c : ℂ, c ≠ 0 ∧ P = model d c

variable {P : ℂ[X]} {d : ℕ} {c z : ℂ}

lemma Normal.der_ne (h : Normal P d) : P.derivative ≠ 0 := by
  intro e
  simpa [e] using h.unit

lemma Normal.crit_ne (h : Normal P d) (hz : Crit P z) : z ≠ 0 := by
  rintro rfl
  exact one_ne_zero (h.unit.symm.trans hz)

lemma Normal.crit_card (h : Normal P d) :
    P.derivative.roots.card = d - 1 := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_derivative, h.deg]

lemma Normal.nearest (h : Normal P d) (hd : 2 ≤ d) :
    ∃ z : ℂ, Crit P z ∧ ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖ := by
  classical
  have ne : P.derivative.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, h.crit_card]
    omega
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ (fun a => ‖a‖) ne
  simp only [Multiset.mem_toFinset, mem_roots h.der_ne, IsRoot.def] at hz hmin
  exact ⟨z, hz, hmin⟩

lemma polynomial_unique {Q : ℂ[X]} (h : P.derivative = Q.derivative)
    (h0 : P.eval 0 = Q.eval 0) : P = Q := by
  have e : derivative (P-Q) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  rw [eq_C_of_derivative_eq_zero e, coeff_zero_eq_eval_zero, eval_sub, h0, sub_self, map_zero]

lemma model_derivative (hd : 0 < d) (hc : c ≠ 0) :
    (model d c).derivative = (1 - C c * X) ^ (d-1) := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : C ((d * c)⁻¹) * C (d : ℂ) * C c = 1 := by
    rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hn hc), map_one]
  simp only [model, derivative_C_mul, map_sub, derivative_one, derivative_pow,
    derivative_X, mul_one, zero_sub]
  linear_combination (1 - C c * X) ^ (d-1) * e

lemma model_normal (hd : 0 < d) (hc : c ≠ 0) : Normal (model d c) d := by
  refine ⟨?_, by simp [model], by simp [model_derivative hd hc]⟩
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [model, natDegree_C_mul (inv_ne_zero (mul_ne_zero hn hc)),
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_pow,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul_X c hc, mul_one]
  · simp [natDegree_C_mul_X c hc]
  · rw [natDegree_one, natDegree_pow, natDegree_sub_eq_right_of_natDegree_lt,
      natDegree_C_mul_X c hc, mul_one]
    · exact hd
    · simp [natDegree_C_mul_X c hc]

lemma model_crit (hd : 2 ≤ d) (hc : c ≠ 0) :
    Crit (model d c) z ↔ z = c⁻¹ := by
  rw [Crit, model_derivative (by omega) hc, eval_pow, eval_sub, eval_one, eval_mul,
    eval_C, eval_X, pow_eq_zero_iff (by omega : d - 1 ≠ 0), sub_eq_zero]
  exact ⟨fun h => by rw [← one_mul z, ← inv_mul_cancel₀ hc, mul_assoc, ← h, mul_one],
    fun h => by rw [h, mul_inv_cancel₀ hc]⟩

lemma model_multiplicity (hd : 2 ≤ d) (hc : c ≠ 0) :
    rootMultiplicity c⁻¹ (model d c).derivative = d-1 := by
  have eq : 1 - C c * X = C (-c) * (X - C c⁻¹) := by
    rw [map_neg, mul_sub, neg_mul, neg_mul, ← map_mul, mul_inv_cancel₀ hc, map_one]
    ring
  rw [model_derivative (by omega) hc, eq, mul_pow, ← map_pow,
    rootMultiplicity_C_mul (pow_ne_zero _ (neg_ne_zero.mpr hc)),
    rootMultiplicity_X_sub_C_pow]

lemma model_value (hd : 2 ≤ d) (hc : c ≠ 0) (hz : Crit (model d c) z) :
    (model d c).eval z / z = 1 / (d : ℂ) := by
  rw [(model_crit hd hc).mp hz]
  simp only [model, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X,
    mul_inv_cancel₀ hc, sub_self, zero_pow (by omega : d ≠ 0), sub_zero, mul_one]
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp

theorem Sharp.bound (hd : 2 ≤ d) (h : Sharp P d) :
    ∃ z : ℂ, z ≠ 0 ∧ Crit P z ∧ 1 / (d : ℝ) ≤ ‖P.eval z / z‖ := by
  rcases h with ⟨z, hz, hZ, hl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨z, hz, hZ, hl.le⟩
  · have e := (model_crit (z := c⁻¹) hd hc).mpr rfl
    exact ⟨_, inv_ne_zero hc, e, by simp [model_value hd hc e]⟩

theorem Sharp.equality (hd : 2 ≤ d) (h : Sharp P d) :
    (∀ z : ℂ, Crit P z → ‖P.eval z / z‖ ≤ 1 / (d : ℝ)) ↔
    ∃ c : ℂ, c ≠ 0 ∧ P = model d c := by
  constructor
  · intro hall
    exact Or.resolve_left h (fun ⟨z, _, hz, hlt⟩ => hlt.not_ge (hall z hz))
  · rintro ⟨c, hc, rfl⟩ z hz
    simp [model_value hd hc hz]

#print axioms Normal.der_ne
#print axioms Normal.crit_ne
#print axioms Normal.crit_card
#print axioms Normal.nearest
#print axioms polynomial_unique
#print axioms model_derivative
#print axioms model_normal
#print axioms model_crit
#print axioms model_multiplicity
#print axioms model_value
#print axioms Sharp.bound
#print axioms Sharp.equality

end DualSmaleMeanValue
