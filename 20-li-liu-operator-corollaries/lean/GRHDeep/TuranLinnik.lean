module

public import GRHApplications.SmoothVariance
public import GRHApplications.TotientSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars GRHApplications GRHApplications.Linnik Finset

namespace Turan

/-- The smoothed window can start beyond the modulus already at scale
φ(q) log(3q)². This uses the divisor estimate, not just q ≤ 2 φ(q)². -/
theorem modulus_bound {q : ℕ} (hq : 1 ≤ q) :
    (q:ℝ) ≤ 8 * Real.log (3 * (q:ℝ)) * q.totient := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (div_le_iff₀ ht).mp
  refine (div_totient_le_sum_inv_totient q hq).trans (le_trans ?_
    (inv_totient_bound hq le_rfl))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  exact fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)⟩

theorem log_bound {x t w : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) (htx : t ≤ x)
    (hw : 1 ≤ w) (hwt : w ≤ t) :
    Real.log (3 * (10^41 * t * w * Real.log (3*x)^2)) ≤ 96 * Real.log (3*x) := by
  have hx0 : 0 < x := by linarith
  have hl := one_le_log_three_mul hx
  have hu : 3 * (10^41 * t * w * Real.log (3*x)^2) ≤ 10^41 * (3*x)^5 := by
    calc
      _ ≤ 3*x * (10^41 * (3*x) * (3*x) * (3*x)^2) := by
        have ht' : t ≤ 3*x := by linarith
        have hw' : w ≤ 3*x := hwt.trans ht'
        gcongr
        · linarith
        · exact Real.log_le_self (by positivity)
      _ = _ := by ring
  have h10 := Real.log_le_log (by norm_num : (0:ℝ) < 10^5)
    (show (10:ℝ)^5 ≤ (3*x)^11 from le_trans (b := (3:ℝ)^11)
      (by norm_num) (by gcongr; linarith))
  refine (Real.log_le_log (by positivity) hu).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [Real.log_pow, Real.log_pow] at h10
  norm_num at h10 ⊢
  linarith only [hl, h10]

/-- A single estimate includes the endpoint w = φ(q). Its strict
inequality forces the number of missing classes to vanish there. -/
theorem weighted_missing (hg : PrimitiveGRH) (q : ℕ) (hq : 1 ≤ q) (w y : ℝ)
    (hw : 1 ≤ w) (hwt : w ≤ q.totient)
    (hy : 2 * 10^41 * (q.totient:ℝ) * w * Real.log (3 * (q:ℝ))^2 ≤ y) :
    ((missing q q y).card:ℝ) * w < q.totient := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let t := (q.totient:ℝ)
  let L := Real.log (3 * (q:ℝ))
  let Y := 10^41 * t * w * L^2
  have hx : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : 1 ≤ t := hw.trans hwt
  have htq : t ≤ q := Nat.cast_le.mpr (Nat.totient_le _)
  have hL : 1 ≤ L := log_scale hq
  have hs : (q:ℝ) ≤ 8 * t * w * L^2 := by
    have hpow : L ≤ L^2 := le_self_pow₀ hL (by decide)
    calc
      _ ≤ 8 * L * t := modulus_bound hq
      _ = 8 * t * 1 * L := by ring
      _ ≤ _ := by gcongr
  have hY : 8 ≤ Y := by unfold Y; linarith only [hx,hs]
  have hqY : (q:ℝ) ≤ Y/2 := by unfold Y; linarith only [hx,hs]
  have hYy : 2*Y ≤ y := by unfold Y t L; linarith only [hy]
  have hm := Smooth.missing_mass hg hY (by linarith : (q:ℝ) ≤ Y) hqY hYy
  have hlog : Sharp.L Y ≤ 96 * L := log_bound hx ht htq hw hwt
  have hpos : 0 ≤ Sharp.L Y := zero_le_one.trans (Sharp.one_L hY)
  let M : ℝ := (missing q q y).card
  change M * w < t
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 10^41 * t * L^2 by positivity)
  calc
    _ = M * Y := by unfold Y; ring
    _ ≤ 10^37 * Sharp.L Y^2 * t^2 := hm
    _ ≤ 10^37 * (96*L)^2 * t^2 := by gcongr
    _ < _ := by linarith only [show 0 < t^2 * L^2 by positivity]

theorem all_classes (hg : PrimitiveGRH) (q : ℕ) (hq : 1 ≤ q) (y : ℝ)
    (hy : 2 * 10^41 * (q.totient:ℝ)^2 * Real.log (3 * (q:ℝ))^2 ≤ y) :
    missing q q y = ∅ := by
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hl := weighted_missing hg q hq _ y ht le_rfl (by linarith only [hy])
  by_contra hn
  have h1 : (1:ℝ) ≤ (missing q q y).card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  exact hl.not_ge (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)

end Turan

/-- At most a δ-fraction of the reduced classes miss a prime in (q,y].
The bound is uniform even when δ depends on q. -/
theorem turan_linnik (hg : PrimitiveGRH) (q : ℕ) (hq : 1 ≤ q) (δ : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ((missing q q (2 * 10^41 * (q.totient:ℝ) * Real.log (3 * (q:ℝ))^2 / δ)).card:ℝ)
      < δ * q.totient := by
  let y := 2 * 10^41 * (q.totient:ℝ) * Real.log (3 * (q:ℝ))^2 / δ
  change ((missing q q y).card:ℝ) < δ * q.totient
  have he : 2 * 10^41 * (q.totient:ℝ) * δ⁻¹ * Real.log (3 * (q:ℝ))^2 = y := by
    unfold y
    ring
  by_cases h : δ⁻¹ ≤ q.totient
  · rw [mul_comm δ, ← div_lt_iff₀ hd, div_eq_mul_inv]
    exact Turan.weighted_missing hg q hq _ y (one_le_inv₀ hd |>.mpr hd1) h he.le
  · have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hu : 2 * 10^41 * (q.totient:ℝ)^2 * Real.log (3 * (q:ℝ))^2 ≤ y := by
      rw [sq, ← mul_assoc, ← he]
      have := le_of_not_ge h
      gcongr
    rw [Turan.all_classes hg q hq y hu, card_empty, Nat.cast_zero]
    positivity

/-- Improved explicit worst-case constant, still with p strictly above q. -/
theorem grh_linnik_log_sq (hg : PrimitiveGRH) (q a : ℕ)
    (hq : 1 ≤ q) (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ q < p ∧
      (p:ℝ) ≤ 2 * 10^41 * (q.totient:ℝ)^2 * Real.log (3 * (q:ℝ))^2 := by
  classical
  let y := 2 * 10^41 * (q.totient:ℝ)^2 * Real.log (3 * (q:ℝ))^2
  by_contra hn
  have hm : a % q ∈ missing q q y := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩
    · rw [Nat.Coprime, ← Nat.gcd_rec q a, Nat.gcd_comm]
      exact ha
    · rintro ⟨p, hp, hc, hl, hu⟩
      exact hn ⟨p, hp, by simpa only [Nat.mod_mod] using hc, Nat.cast_lt.mp hl, hu⟩
  rw [Turan.all_classes hg q hq y le_rfl] at hm
  exact notMem_empty _ hm

end
end GRHDeep
