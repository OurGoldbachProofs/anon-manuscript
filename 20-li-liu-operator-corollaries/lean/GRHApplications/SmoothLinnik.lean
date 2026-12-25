module

public import GRHApplications.ProgressionCoverage

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars

/-- The square-root length suffices up to a fixed multiple of the square root
of the lower endpoint, with no upper restriction on the length. -/
theorem proved_prime_ap_sqrt_interval (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ) (h : ℝ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hqx : (q:ℝ) ≤ x) (ha : a.Coprime q)
    (ht : (q.totient:ℝ) < 10^6 * Real.sqrt x)
    (hh : 2*10^50 * (q.totient:ℝ) * Real.sqrt x * Real.log (3*x)^2 ≤ h) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p:ℝ) ≤ x + h :=
  prime_ap_of_coverage hg x q a h _ hx hq hqx ha le_rfl
    (Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hx (by decide)⟩) ht hh

/-- A single squared logarithm even when the modulus exceeds the square-root scale. -/
theorem proved_prime_ap_interval_smooth (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ) (h : ℝ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hqx : (q:ℝ) ≤ x) (ha : a.Coprime q)
    (hh : 2*10^50 * (q.totient:ℝ) * max (Real.sqrt x) ((q.totient:ℝ)/10^5) *
      Real.log (3*x)^2 ≤ h) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p:ℝ) ≤ x + h := by
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have htx : (q.totient:ℝ) ≤ x := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqx
  refine prime_ap_of_coverage hg x q a h _ hx hq hqx ha (le_max_left _ _) ?_ ?_ hh
  · exact max_le (Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hx (by decide)⟩) (by linarith)
  · linarith [le_max_right (Real.sqrt x) ((q.totient:ℝ)/10^5)]

/-- The smoothed theorem improves the fourth power of log to a square,
retaining a prime strictly larger than its modulus. -/
theorem proved_grh_linnik_log_sq (hg : PrimitiveGRH) (q a : ℕ)
    (hq : 1 ≤ q) (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ q < p ∧
      (p : ℝ) ≤ 4 * 10^50 * (q.totient : ℝ)^2 * Real.log (3 * (q : ℝ))^2 := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq2 : (q:ℝ) ≤ 2 * (q.totient:ℝ)^2 := by exact_mod_cast Linnik.le_two_totient_sq q
  have hL := Linnik.one_le_log_three_mul hq1
  have hs : max (Real.sqrt q) ((q.totient:ℝ)/10^5) ≤ 3/2 * (q.totient:ℝ) := by
    apply max_le _ (by linarith)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨p,hp,he,hl,hu⟩ := proved_prime_ap_interval_smooth hg q q a _ hq1 hq le_rfl ha le_rfl
  refine ⟨p,hp,he,Nat.cast_lt.mp hl, hu.trans ?_⟩
  have hb : (q:ℝ) ≤ 2 * (q.totient:ℝ)^2 * Real.log (3 * (q:ℝ))^2 :=
    hq2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  calc
    _ ≤ (q:ℝ) + 2 * 10^50 * (q.totient:ℝ) * (3/2 * (q.totient:ℝ)) *
        Real.log (3 * (q:ℝ))^2 := by gcongr
    _ ≤ _ := by linarith only [hb, hq1]

end
end GRHApplications
