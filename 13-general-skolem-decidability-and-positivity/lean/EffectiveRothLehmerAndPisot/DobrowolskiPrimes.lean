module
public import EffectiveRothLehmerAndPisot.DobrowolskiFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot
noncomputable section
open Polynomial Finset Matrix Real

variable {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ} (a : DobRoots K d)

lemma dob_companion {p : ℕ} (h : ¬ Function.Injective (fun i => a.z i ^ p)) (i : Fin d) :
    ∃ j, a.z j ≠ a.z i ∧ a.z j ^ p = a.z i ^ p := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨u, v, he, hn⟩ := h
  obtain ⟨σ, hσ⟩ := a.orbit v i
  obtain ⟨t, ht⟩ := a.stable σ
  refine ⟨t u, ?_, ?_⟩
  · rw [← ht, ← hσ]
    exact σ.injective.ne (a.distinct.ne hn)
  · rw [← ht, ← hσ, ← map_pow, ← map_pow, he]

lemma dob_half [DecidableEq K] {p m : ℕ} (h : ¬ Function.Injective (fun i => a.z i ^ p))
    (hc : Nat.Coprime p m) :
    2 * (univ.image fun i => a.z i ^ (p * m)).card ≤
      (univ.image fun i => a.z i ^ m).card := by
  let X := univ.image fun i => a.z i ^ m
  let Y := univ.image fun i => a.z i ^ (p * m)
  have hmap : Set.MapsTo (fun x : K => x ^ p) X Y := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_univ _, by rw [mul_comm, pow_mul]⟩
  change 2 * Y.card ≤ X.card
  rw [card_eq_sum_card_fiberwise hmap, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  obtain ⟨j, hne, he⟩ := dob_companion a h i
  apply one_lt_card.mpr
  refine ⟨a.z j ^ m, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), ?_⟩, a.z i ^ m,
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), ?_⟩, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, he, pow_mul]
  · rw [← pow_mul, mul_comm]
  · intro hm
    have H (n : ℕ) (hn : a.z j ^ n = a.z i ^ n) : orderOf (a.z j / a.z i) ∣ n :=
      orderOf_dvd_of_pow_eq_one (by rw [div_pow, hn, div_self (pow_ne_zero _ (a.nonzero i))])
    have hd := Nat.dvd_gcd (H _ he) (H _ hm)
    rw [hc.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff, div_eq_one_iff_eq (a.nonzero i)] at hd
    exact hne hd

lemma dob_bad_count [NeZero d] (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hb : ∀ p ∈ S, ¬ Function.Injective (fun i => a.z i ^ p)) :
    (S.card : ℝ) * log 2 ≤ log d := by
  classical
  have H : 2 ^ S.card * (univ.image fun i => a.z i ^ (∏ p ∈ S, p)).card ≤ d := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [card_empty, pow_zero, prod_empty, pow_one, one_mul]
      exact card_image_le.trans (by simp)
    | @insert p T ht ih =>
      have ht' : T ⊆ insert p T := subset_insert _ _
      have hc : Nat.Coprime p (∏ q ∈ T, q) :=
        Nat.coprime_prod_right_iff.mpr (fun q hq =>
          (Nat.coprime_primes (hp p (mem_insert_self ..)) (hp q (ht' hq))).mpr
            (fun he => ht (he ▸ hq)))
      rw [prod_insert ht, card_insert_of_notMem ht, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (dob_half a (hb p (mem_insert_self ..)) hc)).trans
        (ih (fun q hq => hp q (ht' hq)) (fun q hq => hb q (ht' hq)))
  have H' : (2 : ℕ) ^ S.card ≤ d :=
    (Nat.le_mul_of_pos_right _ (card_pos.mpr (univ_nonempty.image _))).trans H
  have H'' : (2 : ℝ) ^ S.card ≤ d := by exact_mod_cast H'
  simpa using Real.log_le_log (by positivity) H''

lemma dob_pi {k : ℕ} (hk : 4 ≤ k) :
    ∃ X : ℕ, (X : ℝ) ≤ 257 * (k : ℝ)^2 * log k ∧ 4 * k^2 ≤ X.primesLE.card := by
  let X := ⌈256 * (k : ℝ)^2 * log k⌉₊
  have h4 : 4 ≤ (k : ℝ) := by exact_mod_cast hk
  have hl : 1 ≤ log (k : ℝ) := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  have hk2 : 1 ≤ (k : ℝ)^2 := by nlinarith only [h4]
  have ho : 1 ≤ (k : ℝ)^2 * log k := one_le_mul_of_one_le_of_one_le hk2 hl
  have hlo : 256 * (k : ℝ)^2 * log k ≤ X := Nat.le_ceil _
  have hhi : (X : ℝ) ≤ 257 * (k : ℝ)^2 * log k := by
    have H : (X : ℝ) < 256 * (k : ℝ)^2 * log k + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have h4x : 4 ≤ X := by exact_mod_cast (show 4 ≤ (X : ℝ) by linarith)
  have hx : (X : ℝ) ≤ (k : ℝ)^12 := calc
    _ ≤ 257 * (k : ℝ)^2 * log k := hhi
    _ ≤ (k : ℝ)^9 * k^2 * k := by
      have h9 : 257 ≤ (k : ℝ)^9 :=
        le_trans (by norm_num : (257 : ℝ) ≤ 4^9) (pow_le_pow_left₀ (by norm_num) h4 9)
      have hlog : log (k : ℝ) ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      gcongr
    _ = _ := by ring
  have hxl := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hxl
  norm_num at hxl
  refine ⟨X, hhi, ?_⟩
  rw [Nat.primesLE_card_eq_primeCounting]
  have hpi := Chebyshev.pi_ge_of_four_le h4x
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ hpi)
  push_cast
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))).mpr
  calc
    _ ≤ 4 * (k : ℝ)^2 * (12 * log k) := by gcongr
    _ ≤ 256 * (k : ℝ)^2 * log k * (1 / 2) := by linarith
    _ ≤ _ := by
      have h2 : 1 / 2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
      gcongr

theorem dob_parameter (hd : 3 ≤ d) :
    ∃ k : ℕ, 256 ≤ k ∧ (k : ℝ) * log (log d) ≤ 257 * log d ∧
      128 * log d ≤ (k : ℝ) * log k := by
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have hl : 1 < log (d : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  let L := log (d : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hll : 0 < log L := Real.log_pos hl
  have hle := Real.log_le_self hL.le
  let k := ⌈256 * L / log L⌉₊
  have hm : 256 * L ≤ k * log L :=
    (div_le_iff₀ hll).mp (Nat.le_ceil _)
  have hM : (k : ℝ) * log L ≤ 257 * L := by
    have h : (k : ℝ) < 256 * L / log L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh := (lt_div_iff₀ hll).mp (show (k : ℝ) - 1 < 256 * L / log L by linarith)
    linarith
  have hk : 256 ≤ (k : ℝ) := (mul_le_mul_iff_left₀ hll).mp (by linarith)
  have hlog : log L ≤ 2 * √L := by
    have h := Real.log_le_self (Real.sqrt_nonneg L)
    rw [Real.log_sqrt hL.le] at h
    linarith
  have hs : √L ≤ k := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hL)).mp
    rw [Real.mul_self_sqrt hL.le]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]
  have hklog := Real.log_le_log (Real.sqrt_pos.mpr hL) hs
  rw [Real.log_sqrt hL.le] at hklog
  exact ⟨k, by exact_mod_cast hk, hM, by
    change 128 * L ≤ _
    linarith [mul_le_mul_of_nonneg_left hklog (Nat.cast_nonneg k)]⟩

theorem dob_choose [NeZero d] {k : ℕ} (hk : 256 ≤ k)
    (hl : 128 * log d ≤ (k : ℝ) * log k) :
    ∃ S : Finset ℕ, S.card = k ^ 2 ∧ ∀ p ∈ S, p.Prime ∧ k ≤ p ∧
      (p : ℝ) ≤ 257 * (k : ℝ)^2 * log k ∧ Function.Injective (fun i => a.z i ^ p) := by
  classical
  obtain ⟨X, hX, hc⟩ := dob_pi (show 4 ≤ k by omega)
  let T := X.primesLE.filter (fun p => k ≤ p)
  have ht : 3 * k^2 ≤ T.card := by
    have hle : (X.primesLE.filter (fun p => ¬ k ≤ p)).card ≤ k :=
      (card_le_card (t := range k) (fun p hp =>
        mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2))).trans (by simp)
    have H := card_filter_add_card_filter_not (s := X.primesLE) (fun p => k ≤ p)
    change T.card + _ = _ at H
    have : k ≤ k^2 := Nat.le_self_pow (by decide) k
    omega
  let g := fun p : ℕ => Function.Injective (fun i => a.z i ^ p)
  let B := T.filter (fun p => ¬ g p)
  have hb : B.card ≤ k^2 := by
    have h := dob_bad_count a B
      (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
      (fun _ hp => (mem_filter.mp hp).2)
    have hs : log d ≤ (k : ℝ)^2 / 128 := by
      linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg k))
        (Nat.cast_nonneg k)]
    have hB : (B.card : ℝ) ≤ (k : ℝ)^2 := by
      linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg B.card),
        sq_nonneg (k : ℝ)]
    exact_mod_cast hB
  have ht' := card_filter_add_card_filter_not (s := T) g
  change (T.filter g).card + B.card = T.card at ht'
  obtain ⟨S, hS, hcS⟩ := exists_subset_card_eq (show k^2 ≤ (T.filter g).card by omega)
  refine ⟨S, hcS, fun p hp => ?_⟩
  obtain ⟨htp, hg⟩ := mem_filter.mp (hS hp)
  obtain ⟨hxp, hkp⟩ := mem_filter.mp htp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hxp
  exact ⟨hpr, hkp, le_trans (by exact_mod_cast hle) hX, hg⟩

#print axioms dob_companion
#print axioms dob_half
#print axioms dob_bad_count
#print axioms dob_pi
#print axioms dob_parameter
#print axioms dob_choose

end
end EffectiveRothLehmerAndPisot
