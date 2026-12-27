module

public import FunctionFieldBSDBrauerSiegel.FunctionFieldInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset Polynomial

variable {d q : ℕ}

def away (S : Spectrum d) := univ.filter fun i => ¬ S.z i = 1

theorem awayCard (S : Spectrum d) : (away S).card = d - central S := by
  have h : central S + (away S).card = d := by
    unfold central away
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  omega

theorem specialAway (S : Spectrum d) :
    special S = ∏ i ∈ away S, ‖1 - S.z i‖ := by
  unfold special regularFactor away
  rw [prod_ite, prod_const_one, one_mul]

theorem specialTrivial (S : Spectrum d) : special S ≤ (2 : ℝ)^(d-central S) := by
  rw [specialAway, ← awayCard, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  simpa [S.unit, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (S.z i)

theorem shiftProduct (S : Spectrum d) (q : ℕ) (P : Polynomial ℤ)
    (hp : P.map (Int.castRingHom ℂ) = ∏ i, (X - C ((q : ℂ) * S.z i))) :
    (P.comp (X+C (q : ℤ))).map (Int.castRingHom ℂ) =
      X ^ central S * ∏ i ∈ away S, (X + C (q : ℂ) - C ((q : ℂ)*S.z i)) := by
  rw [map_comp, hp, Polynomial.prod_comp]
  simp only [Polynomial.map_add, map_X, Polynomial.map_C, sub_comp, X_comp, C_comp]
  simp only [map_natCast]
  rw [← prod_filter_mul_prod_filter_not univ (fun i => S.z i = 1)]
  congr 1
  unfold central
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2, mul_one, map_natCast, add_sub_cancel_right]

theorem centralInteger (S : Spectrum d) (hi : IntegralSpectrum S q) :
    ∃ a : ℤ, |(a : ℝ)| = (q : ℝ)^(d-central S) * special S := by
  obtain ⟨P, hp⟩ := hi
  let R := P.comp (X+C (q : ℤ))
  refine ⟨R.coeff (central S), ?_⟩
  have e : (↑(R.coeff (central S)) : ℂ) =
      ∏ i ∈ away S, (q : ℂ) * (1 - S.z i) := by
    change (Int.castRingHom ℂ) (R.coeff (central S)) = _
    rw [← coeff_map, show R.map (Int.castRingHom ℂ) = _ from shiftProduct S q P hp,
      coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, ← constantCoeff_apply, map_prod]
    apply prod_congr rfl
    intros
    simp [mul_sub]
  have h := congrArg norm e
  rw [norm_prod] at h
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_intCast, prod_mul_distrib,
    prod_const, awayCard] at h
  rw [specialAway]
  simpa using h

theorem liouville (S : Spectrum d) (hq : 0 < q) (hi : IntegralSpectrum S q) :
    1 / (q : ℝ)^(d-central S) ≤ special S := by
  obtain ⟨a, ha⟩ := centralInteger S hi
  have hp := specialPositive S
  have hn : a ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, abs_zero] at ha
    exact (ne_of_gt (by positivity : 0 < (q : ℝ)^(d-central S) * special S)) ha.symm
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ)^(d-central S)), mul_comm, ← ha]
  exact_mod_cast Int.one_le_abs hn

#print axioms awayCard
#print axioms specialAway
#print axioms specialTrivial
#print axioms shiftProduct
#print axioms centralInteger
#print axioms liouville

end FunctionFieldBSDBrauerSiegel
