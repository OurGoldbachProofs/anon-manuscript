import CondensedAnalytic.LiquidTheory.LiquidSpectrum

/-! Stretched-exponential envelopes, all positive moments, and a
uniform best-term remainder with no hidden multiplicative constant. -/
noncomputable section
open Finset
namespace CondensedAnalytic.LiquidTheory.Spectrum
variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q : ℕ → ℝ} {b : ℝ} {n : ℕ}
variable {C γ p : ℝ}

def stretch (C b γ : ℝ) (n : ℕ) := C * Real.exp (-(b * (n + 1 : ℝ) ^ γ))

def Gas (x : ι → ℝ) := ∃ C b γ, 0 ≤ C ∧ 0 < b ∧ 0 < γ ∧ Dominated x (stretch C b γ)

lemma stretch_nonneg (hC : 0 ≤ C) (b γ : ℝ) (n : ℕ) : 0 ≤ stretch C b γ n :=
  mul_nonneg hC (Real.exp_pos _).le

lemma stretch_antitone (hC : 0 ≤ C) (hb : 0 ≤ b) (hg : 0 ≤ γ) :
    Antitone (stretch C b γ) := by
  intro n m hnm
  unfold stretch
  gcongr

lemma stretch_le (hC : 0 ≤ C) (hb : 0 ≤ b) (γ : ℝ) (n : ℕ) : stretch C b γ n ≤ C :=
  mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

/-- A non-asymptotic polynomial majorant. -/
lemma exp_power (hb : 0 < b) {z t : ℝ} (hz : 1 ≤ z)
    (k : ℕ) (hk : t ≤ γ * (k : ℝ)) :
    Real.exp (-(b * z ^ γ)) ≤ (k.factorial : ℝ) / b ^ k / z ^ t := by
  have hz' : 0 < z := zero_lt_one.trans_le hz
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ b * z ^ γ) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  calc
    _ = b ^ k * z ^ t := by ring
    _ ≤ b ^ k * (z ^ γ) ^ k := by
      rw [← Real.rpow_natCast (z ^ γ), ← Real.rpow_mul hz'.le]
      gcongr
    _ ≤ _ := h.trans_eq (mul_comm _ _)

theorem gas_poly (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ) (p : ℝ) (n : ℕ) :
    stretch C b γ n ≤
      poly (C * ((⌈p⁻¹ / γ⌉₊.factorial : ℝ) / b ^ ⌈p⁻¹ / γ⌉₊)) p n := by
  unfold stretch poly
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  apply exp_power hb (by simp)
  rw [mul_comm, ← div_le_iff₀ hg]
  exact Nat.le_ceil _

theorem stretch_moment (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ) (hp : 0 < p) :
    Moment (stretch C b γ) p := by
  let r := p / 2
  have he := half_pos hp
  have hC' : 0 ≤ C * ((⌈r⁻¹ / γ⌉₊.factorial : ℝ) / b ^ ⌈r⁻¹ / γ⌉₊) := by positivity
  have h := poly_moment hC' he (half_lt_self hp)
  exact Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (stretch_nonneg hC _ _ n) _)
    (fun n => Real.rpow_le_rpow (stretch_nonneg hC _ _ n) (gas_poly hC hb hg r n) hp.le) h

theorem stretch_summable (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ) :
    Summable (stretch C b γ) := by
  simpa only [Moment, Real.rpow_one] using stretch_moment hC hb hg zero_lt_one

theorem Gas.moment (h : Gas x) (hx : ∀ i, 0 ≤ x i) (hp : 0 < p) : Moment x p := by
  obtain ⟨C,b,γ,hC,hb,hg,hd⟩ := h
  exact (hd.moment hx (stretch_nonneg hC _ _) hp.le (stretch_moment hC hb hg hp)).1

theorem Gas.liquid (h : Gas x) (hx : ∀ i, 0 ≤ x i) {a : ℝ} (ha : 0 < a) : Liquid x a :=
  ⟨a / 2, half_pos ha, half_lt_self ha, h.moment hx (half_pos ha)⟩

lemma stretch_split (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ) (j n : ℕ) :
    stretch C b γ (j+n) ≤
      stretch 1 (b/2) γ n * stretch C (b/2) γ j := by
  unfold stretch
  rw [one_mul, mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  push_cast
  have hn : ((n : ℝ)+1) ^ γ ≤ ((j : ℝ)+n+1) ^ γ := by gcongr; simp
  have hj : ((j : ℝ)+1) ^ γ ≤ ((j : ℝ)+n+1) ^ γ := by gcongr; simp
  nlinarith [mul_le_mul_of_nonneg_left hn hb.le, mul_le_mul_of_nonneg_left hj hb.le]

theorem stretch_tail (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ) (n : ℕ) :
    ∑' j, stretch C b γ (j+n) ≤
      stretch 1 (b/2) γ n * ∑' j, stretch C (b/2) γ j := by
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun j => stretch_split hC hb hg j n)
    ((summable_nat_add_iff n).mpr (stretch_summable hC hb hg))
    ((stretch_summable hC (half_pos hb) hg).mul_left _)

theorem gas_crop (hx : ∀ i, 0 ≤ x i) (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < γ)
    (h : Dominated x (stretch C b γ)) (n : ℕ) :
    ∃ s : Finset ι, s.card ≤ n ∧ ∑' i, rest x s i ≤
      stretch 1 (b/2) γ n * ∑' j, stretch C (b/2) γ j := by
  obtain ⟨s,hs,he⟩ := best_tail h hx (stretch_summable hC hb hg) (stretch_nonneg hC _ _) n
  exact ⟨s,hs,he.trans (stretch_tail hC hb hg n)⟩

end CondensedAnalytic.LiquidTheory.Spectrum
