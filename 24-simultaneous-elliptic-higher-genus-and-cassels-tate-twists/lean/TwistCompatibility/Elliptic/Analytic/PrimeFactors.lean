import TwistCompatibility.Elliptic.Analytic.ShortWindowGRH

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

variable {S : Finset ℕ} {N : ℕ} {ε : ℝ}

theorem radical_le (hn : 0 < N) (hs : S ⊆ N.primeFactors) : (∏ p ∈ S, p) ≤ N :=
  Nat.le_of_dvd hn ((prod_dvd_prod_of_subset S _ id hs).trans (Nat.prod_primeFactors_dvd N))

/-- Each large place consumes at least one factor K of the conductor. -/
theorem large_places (hs : OddSupport S) (hN : (∏ p ∈ S, p) ≤ N) (K : ℕ) :
    K ^ (S.filter fun p => ¬p < K).card ≤ N := by
  let T := S.filter fun p => ¬p < K
  have hn := support_positive hs
  calc
    _ = ∏ _p ∈ T, K := (prod_const _).symm
    _ ≤ ∏ p ∈ T, p := by
      exact prod_le_prod (fun _ hp => Nat.le_of_not_gt (mem_filter.mp hp).2)
    _ ≤ N := le_trans (Nat.le_of_dvd hn (by
      have hd : (∏ p ∈ T, p) ∣ (∏ p ∈ S, p) :=
        prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
      exact hd)) hN

theorem support_bound (hs : OddSupport S) (hN : (∏ p ∈ S, p) ≤ N)
    (he : 0 < ε) (K : ℕ) (hk : (4 : ℝ) ≤ (K : ℝ) ^ ε) :
    (4 : ℝ) ^ S.card ≤ 4 ^ K * (N : ℝ) ^ ε := by
  let T := S.filter fun p => p < K
  let U := S.filter fun p => ¬p < K
  have ht : T.card ≤ K := by
    rw [← card_range K]
    exact card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have hu : (K : ℝ) ^ U.card ≤ (N : ℝ) := by
    exact_mod_cast large_places hs hN K
  have hpow : (4 : ℝ) ^ U.card ≤ (N : ℝ) ^ ε := by
    calc
      _ ≤ ((K : ℝ) ^ ε) ^ U.card := pow_le_pow_left₀ (by norm_num) hk _
      _ = ((K : ℝ) ^ U.card) ^ ε := by
        rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hu he.le
  rw [show S.card = T.card + U.card from (card_filter_add_card_filter_not _).symm, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ht) hpow (by positivity) (by positivity)

theorem four_power_epsilon (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (S : Finset ℕ), OddSupport S → (∏ p ∈ S, p) ≤ N →
      (4 : ℝ) ^ S.card ≤ B * (N : ℝ) ^ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 : ℝ) ^ ε⁻¹)
  refine ⟨4 ^ K, by positivity, fun _ _ hs hN => support_bound hs hN he K ?_⟩
  have h := Real.rpow_le_rpow (by positivity) hK.le he.le
  rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ he.ne', Real.rpow_one] at h

def oddFactors (N : ℕ) : Finset ℕ := N.primeFactors.erase 2

theorem oddFactors_valid (N : ℕ) : OddSupport (oddFactors N) :=
  fun _ hp => ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2, (mem_erase.mp hp).1⟩

open Asymptotics Filter in
theorem factor_growth (he : 0 < ε) :
    (fun N : ℕ => (4 : ℝ) ^ (oddFactors N).card) =O[atTop] (fun N => (N : ℝ) ^ ε) := by
  obtain ⟨B, _, hB⟩ := four_power_epsilon he
  apply IsBigO.of_bound B
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hB N _ (oddFactors_valid N) (radical_le hN (erase_subset _ _))

variable {η X : ℝ}

theorem conductor_log (hη : 0 < η) (hn : 0 < N) (hx : 2 ≤ X) (h : (N : ℝ) ^ η ≤ X) :
    Real.log (2 * N * X) ≤ (2 + η⁻¹) * Real.log X := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hx' : 0 < X := by linarith
  have hy := Real.log_le_log (Real.rpow_pos_of_pos hn' η) h
  rw [Real.log_rpow hn'] at hy
  have hz : Real.log N ≤ η⁻¹ * Real.log X := (le_inv_mul_iff₀ hη).mpr hy
  rw [Real.log_mul (by positivity) hx'.ne', Real.log_mul (by norm_num) hn'.ne']
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]

theorem budget_bound {A B : ℝ} (hη : 0 < η) (hn : 0 < N) (hx : 2 ≤ X)
    (h : (N : ℝ) ^ η ≤ X) (hb : 0 ≤ B) (hf : (4 : ℝ) ^ S.card ≤ B * (N : ℝ) ^ (η/2)) :
    budget A S.card N X ≤
      ((16 * (A + 1)) ^ 2 * B * (2 + η⁻¹) ^ 4) * Real.log X ^ 4 * Real.sqrt X := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (2 * N * X) := Real.log_nonneg (by nlinarith)
  have hs : (N : ℝ) ^ (η / 2) ≤ Real.sqrt X := by
    rw [div_eq_mul_one_div η, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt h
  unfold budget
  calc
    _ ≤ (16 * (A + 1)) ^ 2 * (B * Real.sqrt X) * ((2 + η⁻¹) * Real.log X) ^ 4 := by
      apply mul_le_mul _ (pow_le_pow_left₀ hl (conductor_log hη hn hx h) _) (by positivity)
        (by positivity)
      exact mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left hs hb)) (by positivity)
    _ = _ := by ring

open Filter in
theorem eventual_budget (A : ℝ) (ha : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ (N : ℕ), 0 < N → (N : ℝ) ^ η ≤ X →
      ∀ (S : Finset ℕ), OddSupport S → (∏ p ∈ S, p) ≤ N → budget A S.card N X ≤ X := by
  obtain ⟨B, hb, hf⟩ := four_power_epsilon (half_pos hη)
  let D := (16 * (A + 1)) ^ 2 * B * (2 + η⁻¹) ^ 4
  have hd : 0 < D := by unfold D; positivity
  have ht := (isLittleO_log_rpow_rpow_atTop (↑(4 : ℕ)) (show (0 : ℝ) < 1/2 by norm_num)).def
    (inv_pos.mpr hd)
  filter_upwards [ht, eventually_ge_atTop 2] with X h hx
  intro N hn he S hs hN
  have hx' : 0 ≤ X := by linarith
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  have h₁ : D * Real.log X ^ 4 ≤ Real.sqrt X := (le_inv_mul_iff₀ hd).mp h
  exact (budget_bound hη hn hx he hb.le (hf N S hs hN)).trans
    ((mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg X)).trans_eq (Real.mul_self_sqrt hx'))

/-- Negative twists are transported to a residue class of positive primes by
multiplication with the label of the unit -1. -/
def signedLabel (hs : OddSupport S) (σ : ℤˣ) (a : Label S) : Label S :=
  (readLabel hs (Units.map (Int.castRingHom (ZMod (modulus S))).toMonoidHom σ))⁻¹ * a

def signedClass (hs : OddSupport S) (σ : ℤˣ) (a : Label S) (q : ℕ) : Prop :=
  ∃ v : (ZMod (modulus S))ˣ, (v : ZMod (modulus S)) = ((σ : ℤ) * (q : ℤ) : ℤ) ∧
    readLabel hs v = a

theorem signed_iff (hs : OddSupport S) (σ : ℤˣ) (a : Label S) (q : ℕ) :
    signedClass hs σ a q ↔ matchesClass hs (signedLabel hs σ a) q := by
  let u := Units.map (Int.castRingHom (ZMod (modulus S))).toMonoidHom σ
  have hu : (u : ZMod (modulus S)) = ((σ : ℤ) : ZMod (modulus S)) := rfl
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨u⁻¹ * v, ?_, ?_⟩
    · rw [Units.val_mul, hv, Int.cast_mul, Int.cast_natCast, ← hu, ← mul_assoc,
        Units.inv_mul, one_mul]
    rw [map_mul, map_inv, he]
    rfl
  rintro ⟨v, hv, he⟩
  refine ⟨u * v, ?_, ?_⟩
  · rw [Units.val_mul, hu, hv, Int.cast_mul, Int.cast_natCast]
  rw [map_mul, he]
  exact mul_inv_cancel_left _ _

theorem signed_estimate {C : ℝ} (H : DirichletCharSumGRH C) (hs : OddSupport S)
    (σ : ℤˣ) (a : Label S) (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) :
    |logWeight X (signedClass hs σ a) - X / (4 * 2 ^ S.card)| ≤ 16 * C * scale N X := by
  rw [show signedClass hs σ a = matchesClass hs (signedLabel hs σ a) from
    funext fun q => propext (signed_iff hs σ a q)]
  exact oldClass H hs _ hN hx

open Filter in
theorem eventual_signed {C : ℝ} (H : DirichletCharSumGRH C) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, 0 < N → (N : ℝ) ^ η ≤ X →
      ∀ (σ : ℤˣ) (a : Label (oddFactors N)),
      ∃ q ∈ window X, signedClass (oddFactors_valid N) σ a q := by
  filter_upwards [eventual_budget (16 * C) (mul_nonneg (by norm_num) H.1) hη,
    eventually_ge_atTop 2] with X hb hx
  intro N hn hN σ a
  have h := radical_le (S := oddFactors N) hn (erase_subset _ _)
  obtain ⟨q, hp, hl, hu, hm⟩ := exists_prime H (oddFactors_valid N)
    (signedLabel (oddFactors_valid N) σ a) h hx (hb N hn hN _ (oddFactors_valid N) h)
  exact ⟨q, (mem_window (by linarith : 0 ≤ X)).mpr ⟨hp, hl, hu⟩, (signed_iff _ _ _ _).mpr hm⟩

end TwistCompatibility.Elliptic.Analytic
