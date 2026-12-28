module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallDenominator
public import Mathlib.Analysis.Polynomial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- A single cutoff simultaneously stabilizes positivity and vanishing. -/
theorem stable (P : Polynomial ℚ) :
    ∃ b : ℕ, ∀ m n : ℕ, b < m → b < n →
      (0 < P.eval (m : ℚ) → 0 < P.eval (n : ℚ)) ∧
      (P.eval (m : ℚ) = 0 → P.eval (n : ℚ) = 0) := by
  rcases le_or_gt P.degree 0 with hc | hc
  · refine ⟨0, fun m n _ _ => ?_⟩
    rw [Polynomial.eq_C_of_degree_le_zero hc, Polynomial.eval_C, Polynomial.eval_C]
    exact ⟨id, id⟩
  rcases le_total 0 P.leadingCoeff with hl | hl
  · obtain ⟨z, hz⟩ := Filter.eventually_atTop.mp
      ((P.tendsto_atTop_of_leadingCoeff_nonneg hc hl).eventually_gt_atTop 0)
    obtain ⟨b, hb⟩ := exists_nat_ge z
    refine ⟨b, fun m n hm hn => ?_⟩
    have hm' := hz (m : ℚ) (hb.trans (Nat.cast_le.mpr hm.le))
    have hn' := hz (n : ℚ) (hb.trans (Nat.cast_le.mpr hn.le))
    exact ⟨fun _ => hn', fun h => (hm'.ne' h).elim⟩
  · obtain ⟨z, hz⟩ := Filter.eventually_atTop.mp
      ((P.tendsto_atBot_of_leadingCoeff_nonpos hc hl).eventually_lt_atBot 0)
    obtain ⟨b, hb⟩ := exists_nat_ge z
    refine ⟨b, fun m _ hm _ => ?_⟩
    have hm' := hz (m : ℚ) (hb.trans (Nat.cast_le.mpr hm.le))
    exact ⟨fun h => (hm'.not_ge h.le).elim, fun h => (hm'.ne h).elim⟩

/-- A positive integral value at a large argument forces a corresponding positive
integral value at any suitable prime square in the same denominator class. -/
theorem transfer (P : Polynomial ℚ) :
    ∃ d b : ℕ, 0 < d ∧ ∀ {p u x : ℕ}, u.Prime → b < p → b < u → p ≡ u ^ 2 [MOD d] →
      0 < x → P.eval (p : ℚ) = (x : ℚ) →
      ∃ y : ℕ, 0 < y ∧ P.eval ((u ^ 2 : ℕ) : ℚ) = (y : ℚ) ∧
        (u ^ 2 ∣ y ∨ (u ^ 2).Coprime y) := by
  obtain ⟨d, f, h⟩ := scaled P
  obtain ⟨b, hb⟩ := stable P
  refine ⟨d, max b (d + (f 0).natAbs), h.1, ?_⟩
  intro p u x hu hp hu' hm hx he
  have hp' : 0 < P.eval (p : ℚ) := he.symm ▸ Nat.cast_pos.mpr hx
  have hs := (hb p (u ^ 2) (by omega)
    (lt_of_lt_of_le (by omega : b < u) (Nat.le_self_pow (by decide) u))).1 hp'
  obtain ⟨y, hy, hy'⟩ := h.transfer hm he hs
  exact ⟨y, hy, hy', h.prime_square hu (by omega) hy'⟩

end Ese.Wall
