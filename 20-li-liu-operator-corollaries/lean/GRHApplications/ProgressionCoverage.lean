module

public import GRHApplications.SmoothVariance

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Linnik Finset
open scoped Classical

namespace Smooth
variable {x t w : ℝ}

theorem control_log (hx : 1 ≤ x) (ht : 1 ≤ t) (htx : t ≤ x)
    (hw : Real.sqrt x ≤ w) (hwx : w ≤ x) :
    Real.log (3 * (10^50 * t * w * Real.log (3*x)^2)) ≤ 400 * Real.log (3*x) := by
  let y := 10^50 * t * w * Real.log (3*x)^2
  let T := (3*x)^3
  have ht1 : 1 ≤ T := one_le_pow₀ (by linarith)
  have ht2 : x ≤ T := (show x ≤ 3*x by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hw1 : 1 ≤ w := (Real.one_le_sqrt.mpr hx).trans hw
  have hL := one_le_log_three_mul hx
  have hy : 4 ≤ y := by
    have : 1 ≤ t * w * Real.log (3*x)^2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht hw1)
        (one_le_pow₀ hL)
    unfold y
    linarith only [this]
  have hb : t * Real.log (3*x)^2 ≤ T := by
    unfold T
    rw [show (3*x)^3 = 3*x*(3*x)^2 by ring]
    gcongr
    · linarith
    · exact Real.log_le_self (by linarith)
  have hu : y ≤ x + 10^50 * T * (Real.sqrt x + T) := by
    calc
      y = 10^50 * (t * Real.log (3*x)^2) * w := by unfold y; ring
      _ ≤ 10^50 * T * T := by gcongr; exact hwx.trans ht2
      _ ≤ _ := by
        linarith only [hx, show 0 ≤ T * Real.sqrt x by positivity]
  have hlog := (Real.log_le_log (by linarith : 0 < y) hu).trans (endpoint_log hx ht1 le_rfl)
  change Real.log (3*y) ≤ _
  linarith only [hlog, log_three_mul_le hy]

end Smooth

/-- A uniform coverage theorem with a free length parameter. In the
long-interval range the two ramps save both logarithms in the variance. -/
theorem proved_prime_ap_coverage (hg : PrimitiveGRH) (x : ℝ) (q : ℕ) (h w : ℝ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hqx : (q:ℝ) ≤ x) (hw : Real.sqrt x ≤ w) (hwx : w ≤ x)
    (hh : 2*10^50 * (q.totient:ℝ) * w * Real.log (3*x)^2 ≤ h) :
    10^6 * ((missing q x (x+h)).card:ℝ) * w ≤ (q.totient:ℝ) := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let t := (q.totient:ℝ)
  let L := Real.log (3*x)
  have hx0 : 0 < x := by linarith
  have hw1 : 1 ≤ w := (Real.one_le_sqrt.mpr hx).trans hw
  have ht : 1 ≤ t := by unfold t; exact_mod_cast Nat.totient_pos.mpr hq
  have htx : t ≤ x := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqx
  have hL : 1 ≤ L := one_le_log_three_mul hx
  change 2*10^50 * t * w * L^2 ≤ h at hh
  by_cases hs : t * L^2 ≤ Real.sqrt x
  · have he : missing q x (x+h) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨_,hc,hn⟩ := mem_filter.mp ha
      apply hn
      apply proved_prime_ap_interval hg x q a h hx hq hqx hc
      change 10^50 * (t * L^2) * (Real.sqrt x + t * L^2) ≤ h
      calc
        _ ≤ 10^50 * (t * L^2) * (w+w) := by gcongr; exact hs.trans hw
        _ ≤ _ := by linarith only [hh]
    rw [he, card_empty, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  let Y := 10^50 * t * w * L^2
  have hbig : x ≤ t * w * L^2 := by
    calc
      x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
      _ ≤ t * L^2 * w := mul_le_mul (le_of_not_ge hs) hw (by positivity) (by positivity)
      _ = _ := by ring
  have hy : 8 ≤ Y := by unfold Y; linarith only [hx,hbig]
  have hyx : x ≤ Y/2 := by unfold Y; linarith only [hx,hbig]
  have hyh : 2*Y ≤ x+h := by unfold Y; linarith only [hx,hh]
  have hmass := Smooth.missing_mass hg hy (hqx.trans (by linarith)) hyx hyh
  have hlog : Sharp.L Y ≤ 400 * L := Smooth.control_log hx ht htx hw hwx
  have hlog' : 0 ≤ Sharp.L Y := zero_le_one.trans (Sharp.one_L hy)
  let m := ((missing q x (x+h)).card : ℝ)
  change 10^6 * m * w ≤ t
  apply le_of_mul_le_mul_right _ (show 0 < 10^44 * t * L^2 by positivity)
  calc
    _ = m * Y := by unfold Y; ring
    _ ≤ 10^37 * Sharp.L Y ^ 2 * t^2 := hmass
    _ ≤ 10^37 * (400*L)^2 * t^2 := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ t^2 * L^2 by positivity]

/-- At the requested square-root length the missing proportion has no logarithmic loss. -/
theorem proved_prime_ap_missing (hg : PrimitiveGRH) (x : ℝ) (q : ℕ) (h : ℝ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hqx : (q:ℝ) ≤ x)
    (hh : 2*10^50 * (q.totient:ℝ) * Real.sqrt x * Real.log (3*x)^2 ≤ h) :
    10^6 * ((missing q x (x+h)).card:ℝ) * Real.sqrt x ≤ (q.totient:ℝ) :=
  proved_prime_ap_coverage hg x q h _ hx hq hqx le_rfl
    ((Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hx (by decide)⟩)) hh

theorem prime_ap_of_coverage (hg : PrimitiveGRH) (x : ℝ) (q a : ℕ) (h w : ℝ)
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hqx : (q:ℝ) ≤ x) (ha : a.Coprime q)
    (hw : Real.sqrt x ≤ w) (hwx : w ≤ x) (ht : (q.totient:ℝ) < 10^6 * w)
    (hh : 2*10^50 * (q.totient:ℝ) * w * Real.log (3*x)^2 ≤ h) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p:ℝ) ≤ x + h := by
  by_contra hn
  have hm : a % q ∈ missing q x (x+h) := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩
    · rw [Nat.Coprime, ← Nat.gcd_rec q a, Nat.gcd_comm]
      exact ha
    · simpa [Nat.mod_mod] using hn
  have h1 : (1:ℝ) ≤ (missing q x (x+h)).card := by
    exact_mod_cast card_pos.mpr ⟨_,hm⟩
  have he := proved_prime_ap_coverage hg x q h w hx hq hqx hw hwx hh
  apply not_le_of_gt ht
  exact le_trans (by
    have hw0 := (Real.sqrt_nonneg x).trans hw
    linarith only [mul_le_mul_of_nonneg_right h1 hw0]) he

end
end GRHApplications
