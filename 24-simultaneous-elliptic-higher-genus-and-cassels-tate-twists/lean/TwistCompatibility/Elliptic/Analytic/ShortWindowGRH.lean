import TwistCompatibility.Elliptic.Analytic.CharacterEstimate

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

variable {S : Finset ℕ} {X C A : ℝ} {N m : ℕ} {P : ℕ → Prop}

/-- Uniform threshold for every success factor at least one half. -/
def budget (A : ℝ) (m N : ℕ) (X : ℝ) : ℝ :=
  (16 * (A + 1)) ^ 2 * 4 ^ m * Real.log (2 * N * X) ^ 4

def threshold (C : ℝ) (m N : ℕ) (X : ℝ) : ℝ := budget (16 * C) m N X

theorem error_budget (ha : 0 ≤ A) (hlarge : budget A m N X ≤ X) :
    A * scale N X ≤ X / (16 * 2 ^ m) := by
  let L := Real.log (2 * N * X)
  have hpow : (2 ^ m : ℝ) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hs : 16 * (A + 1) * 2 ^ m * L ^ 2 ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, mul_pow, hpow, ← pow_mul]
    exact hlarge
  have hx : 0 ≤ X := le_trans (by unfold budget; positivity) hlarge
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * 2 ^ m)).mpr
  calc
    _ = Real.sqrt X * (16 * A * 2 ^ m * L ^ 2) := by unfold scale L; ring
    _ ≤ Real.sqrt X * Real.sqrt X := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg X)
      exact le_trans (by gcongr; linarith) hs
    _ = X := Real.mul_self_sqrt hx

theorem mass_lower {p : ℝ} (ha : 0 ≤ A) (hp : 1 / 2 ≤ p)
    (hlarge : budget A m N X ≤ X)
    (he : |logWeight X P - X / (4 * 2 ^ m) * p| ≤ A * scale N X) :
    X / (16 * 2 ^ m) ≤ logWeight X P := by
  have hx : 0 ≤ X := le_trans (by unfold budget; positivity) hlarge
  have h₁ := (abs_le.mp (he.trans (error_budget ha hlarge))).1
  have h₂ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ X / (4 * (2 : ℝ) ^ m))
  have h₃ : X / (4 * 2 ^ m) * (1 / 2) = 2 * (X / (16 * 2 ^ m)) := by ring
  linarith

theorem count_lower (hx : 2 ≤ X) (h : X / (16 * 2 ^ m) ≤ logWeight X P) :
    X / (16 * 2 ^ m * Real.log (2 * X)) ≤ ((window X).filter P).card := by
  rw [div_mul_eq_div_div, div_le_iff₀ (Real.log_pos (by linarith : 1 < 2 * X))]
  apply h.trans
  rw [logWeight, ← sum_filter, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro q hq
  have hq' := (mem_window (by linarith : 0 ≤ X)).mp (mem_filter.mp hq).1
  exact Real.log_le_log (by linarith [hq'.2.1]) hq'.2.2

theorem prime_of_mass (hx : 2 ≤ X) (h : 0 < logWeight X P) :
    ∃ q : ℕ, Nat.Prime q ∧ X < (q : ℝ) ∧ (q : ℝ) ≤ 2 * X ∧ P q := by
  by_contra! he
  have hz : logWeight X P = 0 := by
    apply sum_eq_zero
    intro q hq
    obtain ⟨hp, hl, hr⟩ := (mem_window (by linarith : 0 ≤ X)).mp hq
    exact ite_eq_right (he q hp hl hr)
  exact (ne_of_gt h) hz

theorem window_lower (H : DirichletCharSumGRH C) (hs : OddSupport S) (a : Label S)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) :
    X / (16 * 2 ^ S.card) ≤ logWeight X (matchesClass hs a) := by
  apply mass_lower (p := 1) (mul_nonneg (by norm_num) H.1) (by norm_num) hlarge
  rw [mul_one]
  exact oldClass H hs a hN hx

theorem prime_lower (H : DirichletCharSumGRH C) (hs : OddSupport S) (a : Label S)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) :
    X / (16 * 2 ^ S.card * Real.log (2 * X)) ≤
      ((window X).filter (matchesClass hs a)).card :=
  count_lower hx (window_lower H hs a hN hx hlarge)

theorem exists_prime (H : DirichletCharSumGRH C) (hs : OddSupport S) (a : Label S)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) :
    ∃ q : ℕ, Nat.Prime q ∧ X < (q : ℝ) ∧ (q : ℝ) ≤ 2 * X ∧ matchesClass hs a q := by
  have : 0 < X := by linarith
  exact prime_of_mass hx (lt_of_lt_of_le (by positivity) (window_lower H hs a hN hx hlarge))

/-- Arbitrary exact label criteria carry over, with their quantifiers unchanged. -/
theorem reachable_iff (H : DirichletCharSumGRH C) (hs : OddSupport S) (T : Label S → Prop)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) (hlarge : threshold C S.card N X ≤ X) :
    (∃ a, T a) ↔ ∃ q, q ∈ window X ∧ ∃ a, matchesClass hs a q ∧ T a := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨q, hp, hl, hr, hq⟩ := exists_prime H hs a hN hx hlarge
    exact ⟨q, (mem_window (by linarith : 0 ≤ X)).mpr ⟨hp, hl, hr⟩, a, hq, ha⟩
  rintro ⟨_, _, a, _, ha⟩
  exact ⟨a, ha⟩

end TwistCompatibility.Elliptic.Analytic
