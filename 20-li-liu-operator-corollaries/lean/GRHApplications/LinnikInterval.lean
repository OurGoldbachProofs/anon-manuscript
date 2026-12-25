module

public import GRHPillars.PrimeEstimates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications

open GRHPillars Finset
noncomputable section

/-- At real endpoints at most one unit is lost on passing to integer counts.
The lower endpoint may be smaller than the modulus. -/
theorem prime_ap_of_theta_gap (hg : PrimitiveGRH) {q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) {x y : ℝ} (hx : 0 ≤ x) (hy : 4 ≤ y) (hqy : (q : ℝ) ≤ y)
    (hgap : 1 + (q.totient : ℝ) *
      (8 * (psiConstant + 2) * Real.sqrt y * Real.log y ^ 2) < y - x) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p : ℝ) ≤ y := by
  have hD := psiConstant_pos
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hxy : x ≤ y := by
    have hpos := lt_trans (by positivity) hgap
    exact (sub_pos.mp hpos).le
  have hfl : 4 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa)
  have hfy := Nat.floor_le (show 0 ≤ y by linarith)
  have hlf : 0 ≤ Real.log ⌊y⌋₊ :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ ⌊y⌋₊ by omega))
  have hlog : Real.log ⌊y⌋₊ ≤ Real.log y := Real.log_le_log (by positivity) hfy
  have hsize : 8 * (psiConstant + 2) * Real.sqrt ⌊y⌋₊ * Real.log ⌊y⌋₊ ^ 2 <
      ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) / q.totient := by
    refine lt_of_le_of_lt (b := 8 * (psiConstant + 2) * Real.sqrt y * Real.log y ^ 2)
      (by gcongr) ?_
    rw [lt_div_iff₀ hφ]
    linarith only [hgap, Nat.floor_le hx, Nat.lt_floor_add_one y]
  have hfxy := Nat.floor_mono hxy
  have hθ := (abs_le.mp (proved_theta_interval hg ⌊y⌋₊ q a ⌊x⌋₊ ⌊y⌋₊
    hfl hq (Nat.le_floor hqy) ha hfxy le_rfl)).1
  have hlt : progressionTheta q a ⌊x⌋₊ < progressionTheta q a ⌊y⌋₊ := by
    linarith only [hθ, hsize]
  let A (n : ℕ) := (Ioc 0 n).filter fun p => p.Prime ∧ p % q = a % q
  have hns : ¬ A ⌊y⌋₊ ⊆ A ⌊x⌋₊ := by
    intro hs
    have he : A ⌊x⌋₊ = A ⌊y⌋₊ :=
      Subset.antisymm (filter_subset_filter _ (Ioc_subset_Ioc le_rfl hfxy)) hs
    change (∑ p ∈ A ⌊x⌋₊, Real.log p) < ∑ p ∈ A ⌊y⌋₊, Real.log p at hlt
    rw [he] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨p, hp, hpn⟩ := not_subset.mp hns
  obtain ⟨hm, hpa⟩ := mem_filter.mp hp
  obtain ⟨hp0, hpy⟩ := mem_Ioc.mp hm
  exact ⟨p, hpa.1, hpa.2, (Nat.floor_lt hx).mp (lt_of_not_ge fun h =>
    hpn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0, h⟩, hpa⟩)), (Nat.cast_le.mpr hpy).trans hfy⟩

namespace Linnik

theorem one_le_log_three_mul {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.log (3*x) :=
  (show 1 ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
    (Real.log_le_log (by norm_num) (by linarith))

theorem endpoint_log {x s : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s) (hs' : s ≤ (3*x)^3) :
    Real.log (x + 10^50 * s * (Real.sqrt x + s)) ≤ 200 * Real.log (3*x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : 1 ≤ 3*x := by linarith
  have h2 : x ≤ (3*x)^3 :=
    (show x ≤ 3*x by linarith).trans (le_self_pow₀ h1 (by decide))
  have h3 : Real.sqrt x ≤ (3*x)^3 :=
    (Real.sqrt_le_iff.mpr ⟨hx0.le, le_self_pow₀ hx (by decide)⟩).trans h2
  have hb : x + 10^50 * s * (Real.sqrt x + s) ≤ 10^51 * (3*x)^6 := by
    calc
      _ ≤ (3*x)^6 + 10^50 * (3*x)^3 * ((3*x)^3 + (3*x)^3) := by
        have h4 : x ≤ (3*x)^6 := h2.trans (pow_le_pow_right₀ h1 (by decide))
        gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (3*x)^6 by positivity]
  refine (Real.log_le_log (by positivity) hb).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 10)
    (show 10 ≤ (3*x)^3 by
      exact (show (10 : ℝ) ≤ 3^3 by norm_num).trans (by gcongr; linarith))
  rw [Real.log_pow] at hl
  norm_num at hl ⊢
  linarith only [hl, one_le_log_three_mul hx]

theorem endpoint_sqrt {x s : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s) :
    Real.sqrt (x + 10^50 * s * (Real.sqrt x + s)) ≤
      2 * 10^25 * (Real.sqrt x + s) := by
  have hx0 : 0 ≤ x := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 : x ≤ (Real.sqrt x + s)^2 := by
    calc
      x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
      _ ≤ _ := by gcongr; linarith
  have h2 : s * (Real.sqrt x + s) ≤ (Real.sqrt x + s)^2 := by
    rw [sq]
    gcongr
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  linarith only [h1, h2, sq_nonneg (Real.sqrt x + s)]

theorem interval_parameters {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    let s := (q.totient : ℝ) * Real.log (3*x)^2
    let y := x + 10^50 * s * (Real.sqrt x + s)
    4 ≤ y ∧ (q : ℝ) ≤ y ∧
      1 + (q.totient : ℝ) * (8 * (psiConstant + 2) * Real.sqrt y * Real.log y ^ 2) < y - x := by
  intro s y
  have h1 : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h2 : (q.totient : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans hqx
  have hL := one_le_log_three_mul hx
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hL)
  have hs' : s ≤ (3*x)^3 := by
    rw [show (3*x)^3 = 3*x * (3*x)^2 by ring]
    unfold s
    have h' : (q.totient : ℝ) ≤ 3*x := by linarith
    gcongr
    exact Real.log_le_self (by linarith)
  have h3 : 1 ≤ s * (Real.sqrt x + s) :=
    one_le_mul_of_one_le_of_one_le hs (hs.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  have hy : 4 ≤ y := by unfold y; linarith only [hx, h3]
  have hxy : x ≤ y := by unfold y; linarith only [h3]
  refine ⟨hy, hqx.trans hxy, ?_⟩
  have hp := psiConstant_pos
  have hlogy := Real.log_nonneg (show 1 ≤ y by linarith)
  have hl : Real.log y ≤ 200 * Real.log (3*x) := endpoint_log hx hs hs'
  have hr : Real.sqrt y ≤ 2 * 10^25 * (Real.sqrt x + s) := endpoint_sqrt hx hs
  calc
    _ ≤ 1 + (q.totient : ℝ) *
        (8 * (10^17 + 2) * (2 * 10^25 * (Real.sqrt x + s)) *
          (200 * Real.log (3*x)) ^ 2) := by gcongr; exact psiConstant_le
    _ = 1 + (8 * (10^17 + 2) * (2 * 10^25) * 200^2) * (s * (Real.sqrt x + s)) := by
      unfold s
      ring
    _ < _ := by unfold y; linarith only [h3]

end Linnik

/-- A uniform interval theorem at all relative sizes of the modulus.
Its two terms cover the cases where the interval is short or long relative to x. -/
theorem proved_prime_ap_interval (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ) (h : ℝ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : a.Coprime q)
    (hh : 10^50 * ((q.totient : ℝ) * Real.log (3*x)^2) *
      (Real.sqrt x + (q.totient : ℝ) * Real.log (3*x)^2) ≤ h) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p : ℝ) ≤ x + h := by
  obtain ⟨hy, hqy, hgap⟩ := Linnik.interval_parameters hx hq hqx
  obtain ⟨p, hp, hc, hpx, hpy⟩ :=
    prime_ap_of_theta_gap hg hq ha (by linarith : 0 ≤ x) hy hqy hgap
  exact ⟨p, hp, hc, hpx, hpy.trans (add_le_add_right hh x)⟩

/-- In the square-root range of the modulus the length need only be of order
φ(q) √x log²(3x). There is no upper bound on h. -/
theorem proved_prime_ap_short_interval (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ) (h : ℝ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : a.Coprime q)
    (hsmall : (q.totient : ℝ) * Real.log (3*x)^2 ≤ Real.sqrt x)
    (hh : 2 * 10^50 * (q.totient : ℝ) * Real.sqrt x * Real.log (3*x)^2 ≤ h) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p : ℝ) ≤ x + h := by
  apply proved_prime_ap_interval hg x q a h (by linarith) hq hqx ha
  calc
    _ ≤ 10^50 * ((q.totient : ℝ) * Real.log (3*x)^2) * (Real.sqrt x + Real.sqrt x) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hsmall _) (by positivity)
    _ ≤ h := by convert hh using 1; ring

/-- The usual short-interval formulation h ≤ x, including real endpoints. -/
theorem proved_prime_ap_short_interval_le (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ) (h : ℝ)
    (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : a.Coprime q)
    (hh : 2 * 10^50 * (q.totient : ℝ) * Real.sqrt x * Real.log (3*x)^2 ≤ h)
    (hhx : h ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p : ℝ) ≤ x + h := by
  apply proved_prime_ap_short_interval hg x q a h hx hq hqx ha _ hh
  have hx0 : 0 < x := by linarith
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hx0)
  rw [Real.mul_self_sqrt hx0.le]
  linarith only [hh, hhx, hx0]

end
end GRHApplications
