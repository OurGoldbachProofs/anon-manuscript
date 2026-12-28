module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- A polynomial with strictly positive leading coefficient eventually takes
positive values on the natural numbers. -/
theorem eventually_positive (P : Polynomial ℚ) (hP : 0 < P.leadingCoeff) :
    ∃ B : ℕ, ∀ n > B, 0 < P.eval (n : ℚ) := by
  rcases le_or_gt P.degree 0 with hc | hc
  · refine ⟨0, fun n _ => ?_⟩
    rw [Polynomial.eq_C_of_degree_le_zero hc, Polynomial.eval_C]
    unfold Polynomial.leadingCoeff at hP
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hc] at hP
    exact hP
  obtain ⟨z, hz⟩ := Filter.eventually_atTop.mp
    ((P.tendsto_atTop_of_leadingCoeff_nonneg hc hP.le).eventually_gt_atTop 0)
  obtain ⟨B, hB⟩ := exists_nat_ge z
  exact ⟨B, fun n hn => hz (n : ℚ) (hB.trans (Nat.cast_le.mpr hn.le))⟩

theorem eventually_natural (P : Polynomial ℤ) (hP : 0 < P.leadingCoeff) :
    ∃ B : ℕ, ∀ n > B, ∃ x : ℕ, 0 < x ∧ P.eval (n : ℤ) = (x : ℤ) ∧
      (P.map (Int.castRingHom ℚ)).eval (n : ℚ) = (x : ℚ) := by
  have h' : 0 < (P.map (Int.castRingHom ℚ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]
    exact Int.cast_pos.mpr hP
  obtain ⟨B, hB⟩ := eventually_positive _ h'
  refine ⟨B, fun n hn => ?_⟩
  have H : (P.map (Int.castRingHom ℚ)).eval (n : ℚ) = ((P.eval (n : ℤ) : ℤ) : ℚ) := by
    have e := Polynomial.eval_map_apply (p := P) (Int.castRingHom ℚ) (n : ℤ)
    change (P.map (Int.castRingHom ℚ)).eval ((n : ℤ) : ℚ) = _ at e
    rw [Int.cast_natCast] at e
    exact e
  have hp := hB n hn
  rw [H] at hp
  have hpos : 0 < P.eval (n : ℤ) := Int.cast_pos.mp hp
  refine ⟨(P.eval (n : ℤ)).toNat, by omega, (Int.toNat_of_nonneg hpos.le).symm, ?_⟩
  rw [H]
  exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm

theorem positive_increment {P : Polynomial ℤ} (hp : 0 < P.leadingCoeff) :
    0 < (P + 1).leadingCoeff := by
  have ho : 0 < (1 : Polynomial ℤ).leadingCoeff := by rw [Polynomial.leadingCoeff_one]; decide
  rcases lt_trichotomy P.degree (1 : Polynomial ℤ).degree with h | h | h
  · rw [Polynomial.leadingCoeff_add_of_degree_lt h]
    exact ho
  · rw [Polynomial.leadingCoeff_add_of_degree_eq h (add_pos hp ho).ne']
    exact add_pos hp ho
  · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt h]
    exact hp

theorem positive_split {P : Polynomial ℤ} (hp : 0 < P.leadingCoeff) :
    0 < (P * (P + 1)).leadingCoeff := by
  rw [Polynomial.leadingCoeff_mul]
  exact mul_pos hp (positive_increment hp)

/-- The affine denominator with primitive coefficients, specialized at an integer. -/
noncomputable def progression (q : ℕ) (b : ℤ) : Polynomial ℤ :=
  Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C b

end Ese.Wall
