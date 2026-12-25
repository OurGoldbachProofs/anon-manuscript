module

public import GRHApplications.TotientSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

theorem totient_ratio_le {q N : ℕ} (hq : 1 ≤ q) (hu : q ≤ N) :
    (q:ℝ) ≤ 8 * Real.log (3 * (N:ℝ)) * q.totient := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hs : q.divisors ⊆ Icc 1 q := fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)⟩
  apply (div_le_iff₀ ht).mp
  exact (div_totient_le_sum_inv_totient q hq).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (inv_totient_bound hq hu))

theorem centre_totient {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) :
    ‖centre q a‖ ≤ 1 / (q.totient:ℝ) := by
  have hc := centre_moebius q a hq
  simp only [ha.gcd_eq_one, Nat.div_one] at hc
  rw [hc, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases ArithmeticFunction.moebius_eq_or q with e|e|e <;> simp [e]

theorem centre_bound {q a N : ℕ} (hq : 1 ≤ q) (hu : q ≤ N) (ha : a.Coprime q) :
    ‖GRHPillars.centre q a‖ ≤ 8 * Real.log (3 * (N:ℝ)) / q := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hk : (0:ℝ) < q := by exact_mod_cast hq
  exact (centre_totient hq ha).trans
    ((div_le_div_iff₀ ht hk).mpr (by rw [one_mul]; exact totient_ratio_le hq hu))

end
end GRHApplications
