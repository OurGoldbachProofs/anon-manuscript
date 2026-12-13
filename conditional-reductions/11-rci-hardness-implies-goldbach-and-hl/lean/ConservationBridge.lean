import FiniteEnsemble

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RciGoldbach

noncomputable section
open Finset

open Filter

structure SieveSeparation (P C₁ D₀ : Finset ℕ) (A : ℕ → Prop) [DecidablePred A]
    (L U : ℝ) : Prop where
  disj : Disjoint P C₁
  hC₁ : C₁.Nonempty
  hD₀ : D₀.Nonempty
  hLower : L ≤ (hits (P ∪ C₁) A : ℝ)
  hUpper : (hits D₀ A : ℝ) ≤ U

section
variable {P C₁ D₀ : Finset ℕ} {A : ℕ → Prop} [DecidablePred A]
  {L U scale ε : ℝ} {w₁ w₀ : ℕ → ℝ}

theorem prime_absence_advantage_lower (h : SieveSeparation P C₁ D₀ A L U)
    (hz : hits P A = 0) :
    L / C₁.card - U / D₀.card ≤ prob C₁ A - prob D₀ A ∧
    L / C₁.card - U / D₀.card ≤ adv A C₁ D₀ := by
  have e : L / C₁.card - U / D₀.card ≤ prob C₁ A - prob D₀ A := by
    rw [prob, hits_eq_of_prime_absence A h.disj hz, prob]
    exact sub_le_sub (div_le_div_of_nonneg_right h.hLower (by positivity))
      (div_le_div_of_nonneg_right h.hUpper (by positivity))
  exact ⟨e, e.trans (le_abs_self _)⟩

theorem rci_hardness_implies_prime_hit (h : SieveSeparation P C₁ D₀ A L U)
    (ha : adv A C₁ D₀ < L / C₁.card - U / D₀.card) :
    0 < hits P A ∧ ∃ p ∈ P, A p := by
  have hp : 0 < hits P A :=
    Nat.pos_of_ne_zero fun hz => ha.not_ge (prime_absence_advantage_lower h hz).2
  obtain ⟨p, hmem⟩ := card_pos.mp hp
  exact ⟨hp, p, mem_filter.mp hmem⟩

theorem weighted_rci_hardness_implies_prime_hit (hd : Disjoint P C₁)
    (hc : 0 < totalWeight C₁ w₁) (hd₀ : 0 < totalWeight D₀ w₀)
    (_hw : ∀ p ∈ P, 0 ≤ w₁ p) (hl : L ≤ wHits (P ∪ C₁) w₁ A)
    (hu : wHits D₀ w₀ A ≤ U)
    (ha : wAdv A C₁ w₁ D₀ w₀ < L / totalWeight C₁ w₁ - U / totalWeight D₀ w₀) :
    ∃ p ∈ P, A p := by
  by_contra! hz
  rw [← wHits_eq_of_prime_absence A w₁ hd hz] at hl
  exact ha.not_ge ((sub_le_sub (div_le_div_of_nonneg_right hl hc.le)
    (div_le_div_of_nonneg_right hu hd₀.le)).trans (le_abs_self _))

theorem rci_implies_hits_lower_bound {U_rate : ℝ} (hd : Disjoint P C₁)
    (hl : L ≤ (hits (P ∪ C₁) A : ℝ)) (hu : prob D₀ A ≤ U_rate)
    (ha : adv A C₁ D₀ ≤ ε) :
    L - C₁.card * (U_rate + ε) ≤ (hits P A : ℝ) := by
  rw [hits_disjUnion A hd, Nat.cast_add] at hl
  by_cases hc : C₁.Nonempty
  · have he : prob C₁ A ≤ U_rate + ε := by linarith [(abs_le.mp ha).2]
    have hpos : (0 : ℝ) < C₁.card := Nat.cast_pos.mpr hc.card_pos
    linarith [(div_le_iff₀ hpos).mp he]
  · simp [not_nonempty_iff_eq_empty.mp hc, hits] at hl ⊢
    exact hl

theorem scaled_rci_implies_prime_hit {r₁ r₀ gap : ℝ}
    (h : SieveSeparation P C₁ D₀ A L U) (hs : 0 < scale)
    (hl : r₁ * scale ≤ L / C₁.card) (hu : U / D₀.card ≤ r₀ * scale)
    (hg : gap ≤ r₁ - r₀) (ha : adv A C₁ D₀ < gap * scale) : 0 < hits P A := by
  apply (rci_hardness_implies_prime_hit h ?_).1
  linarith only [hl, hu, ha, mul_le_mul_of_nonneg_right hg hs.le]

theorem bv_half_rci_implies_prime_hit
    (h : SieveSeparation P C₁ D₀ A L U) (hs : 0 < scale)
    (hl : 126065 / 100000 * scale ≤ L / C₁.card) (hu : U / D₀.card ≤ 100008 / 100000 * scale)
    (ha : adv A C₁ D₀ < 2605 / 10000 * scale) : 0 < hits P A :=
  scaled_rci_implies_prime_hit h hs hl hu (le_of_lt (by norm_num)) ha

theorem bfi_four_sevenths_rci_implies_prime_hit
    (h : SieveSeparation P C₁ D₀ A L U) (hs : 0 < scale)
    (hl : 131908 / 100000 * scale ≤ L / C₁.card) (hu : U / D₀.card ≤ 100001 / 100000 * scale)
    (ha : adv A C₁ D₀ < 3190 / 10000 * scale) : 0 < hits P A :=
  scaled_rci_implies_prime_hit h hs hl hu (le_of_lt (by norm_num)) ha

theorem lichtman_goldbach_rci_implies_prime_hit
    (h : SieveSeparation P C₁ D₀ A L U) (hs : 0 < scale)
    (hl : 131530 / 100000 * scale ≤ L / C₁.card) (hu : U / D₀.card ≤ 100008 / 100000 * scale)
    (ha : adv A C₁ D₀ < 3152 / 10000 * scale) : 0 < hits P A :=
  scaled_rci_implies_prime_hit h hs hl hu (le_of_lt (by norm_num)) ha

theorem pascadi_twin_rci_implies_prime_hit
    (h : SieveSeparation P C₁ D₀ A L U) (hs : 0 < scale)
    (hl : 134453 / 100000 * scale ≤ L / C₁.card) (hu : U / D₀.card ≤ 100001 / 100000 * scale)
    (ha : adv A C₁ D₀ < 3445 / 10000 * scale) : 0 < hits P A :=
  scaled_rci_implies_prime_hit h hs hl hu (le_of_lt (by norm_num)) ha

theorem eh_semiprime_rci_implies_prime_hit
    (h : SieveSeparation P C₁ D₀ A L U) (hs : 0 < scale)
    (hl : 2 * scale ≤ L / C₁.card) (hu : U / D₀.card ≤ 1 * scale)
    (ha : adv A C₁ D₀ < 1 * scale) : 0 < hits P A :=
  scaled_rci_implies_prime_hit h hs hl hu (by norm_num) ha

theorem selberg_bv_rci_implies_prime_hit (hd : Disjoint P C₁)
    (hc : 0 < totalWeight C₁ w₁) (hd₀ : 0 < totalWeight D₀ w₀)
    (hw : ∀ p ∈ P, 0 ≤ w₁ p) (hl : L ≤ wHits (P ∪ C₁) w₁ A)
    (hu : wHits D₀ w₀ A ≤ U) (hs : 0 < scale)
    (hl' : 132626 / 100000 * scale ≤ L / totalWeight C₁ w₁)
    (hu' : U / totalWeight D₀ w₀ ≤ scale)
    (ha : wAdv A C₁ w₁ D₀ w₀ < 3262 / 10000 * scale) : ∃ p ∈ P, A p := by
  apply weighted_rci_hardness_implies_prime_hit hd hc hd₀ hw hl hu
  linarith only [hs, hl', hu', ha]

variable {ι : Type*} {I : Finset ι} {S : ι → Finset ℕ}

theorem multi_prime_hybrid_adv_le (he : C₁ = I.biUnion S)
    (hd : Set.PairwiseDisjoint (I : Set ι) S) (hi : I.Nonempty)
    (hs : ∀ i ∈ I, (S i).Nonempty) (ha : ∀ i ∈ I, adv A (S i) D₀ ≤ ε) :
    adv A C₁ D₀ ≤ ε := by
  obtain ⟨j, hj⟩ := hi
  obtain ⟨x, hx⟩ := hs j hj
  have hc : (0 : ℝ) < C₁.card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, he.symm ▸ mem_biUnion.mpr ⟨j, hj, hx⟩⟩)
  have e : (hits C₁ A : ℝ) - prob D₀ A * C₁.card =
      ∑ i ∈ I, ((hits (S i) A : ℝ) - prob D₀ A * (S i).card) := by
    rw [sum_sub_distrib, ← mul_sum, he, card_biUnion hd, Nat.cast_sum]
    congr 1
    have ind (T : Finset ℕ) : (hits T A : ℝ) = ∑ m ∈ T, if A m then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [hits]
    simp_rw [ind]
    exact sum_biUnion hd
  rw [adv, prob, div_sub' hc.ne', mul_comm (C₁.card : ℝ), abs_div, abs_of_pos hc, div_le_iff₀ hc, e]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [he, card_biUnion hd, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hp : (0 : ℝ) < (S i).card := Nat.cast_pos.mpr (hs i hi).card_pos
  have h := ha i hi
  rw [adv, prob, div_sub' hp.ne', mul_comm ((S i).card : ℝ), abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  exact h

theorem multi_prime_hybrid_implies_prime_hit (h : SieveSeparation P C₁ D₀ A L U)
    (he : C₁ = I.biUnion S) (hd : Set.PairwiseDisjoint (I : Set ι) S) (hi : I.Nonempty)
    (hs : ∀ i ∈ I, (S i).Nonempty)
    (ha : ∀ i ∈ I, adv A (S i) D₀ < L / C₁.card - U / D₀.card) : 0 < hits P A := by
  obtain ⟨j, hj, hm⟩ := I.exists_max_image (fun i => adv A (S i) D₀) hi
  exact (rci_hardness_implies_prime_hit h
    ((multi_prime_hybrid_adv_le he hd hi hs hm).trans_lt (ha j hj))).1

end

abbrev linearShiftTester (a b m : ℕ) : Prop := Nat.Prime (a * m + b)
abbrev twinTester := linearShiftTester 1 2
abbrev polignacTester (h : ℕ) := linearShiftTester 1 (2 * h)
abbrev sophieGermainTester := linearShiftTester 2 1
abbrev goldbachTester (H m : ℕ) : Prop := m < H ∧ Nat.Prime (H - m)

theorem rci_implies_goldbach_pair {P C₁ D₀ : Finset ℕ} {H : ℕ} {L U : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p < H)
    (h : SieveSeparation P C₁ D₀ (goldbachTester H) L U)
    (ha : adv (goldbachTester H) C₁ D₀ < L / C₁.card - U / D₀.card) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = H := by
  obtain ⟨p, hmem, hlt, hq⟩ := (rci_hardness_implies_prime_hit h ha).2
  exact ⟨p, H - p, (hp p hmem).1, hq, Nat.add_sub_of_le hlt.le⟩

variable {P C₁ D₀ : ℕ → Finset ℕ} {L U : ℕ → ℝ} {X : ℕ → ℕ}

theorem infinitely_often_rci_implies_infinite_shifted_primes (a b : ℕ)
    (hx : Tendsto X atTop atTop) (hp : ∀ n, ∀ p ∈ P n, Nat.Prime p ∧ X n ≤ p)
    (hf : ∃ᶠ n in atTop, Nonempty (SieveSeparation (P n) (C₁ n) (D₀ n)
      (linearShiftTester a b) (L n) (U n)) ∧
      adv (linearShiftTester a b) (C₁ n) (D₀ n) < L n / (C₁ n).card - U n / (D₀ n).card) :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime (a * p + b)}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨bnd, hb⟩
  obtain ⟨n, ⟨⟨h⟩, ha⟩, hn⟩ := (hf.and_eventually (hx.eventually (eventually_gt_atTop bnd))).exists
  obtain ⟨p, hm, ht⟩ := (rci_hardness_implies_prime_hit h ha).2
  exact (hn.trans_le (hp n p hm).2).not_ge (hb (show p ∈ {p : ℕ |
    Nat.Prime p ∧ Nat.Prime (a * p + b)} from ⟨(hp n p hm).1, ht⟩))

theorem infinitely_often_rci_implies_twin_primes
    (hx : Tendsto X atTop atTop) (hp : ∀ n, ∀ p ∈ P n, Nat.Prime p ∧ X n ≤ p)
    (hf : ∃ᶠ n in atTop, Nonempty (SieveSeparation (P n) (C₁ n) (D₀ n)
      twinTester (L n) (U n)) ∧
      adv twinTester (C₁ n) (D₀ n) < L n / (C₁ n).card - U n / (D₀ n).card) :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite := by
  simpa only [one_mul] using infinitely_often_rci_implies_infinite_shifted_primes 1 2 hx hp hf

theorem infinitely_often_rci_implies_polignac (h : ℕ)
    (hx : Tendsto X atTop atTop) (hp : ∀ n, ∀ p ∈ P n, Nat.Prime p ∧ X n ≤ p)
    (hf : ∃ᶠ n in atTop, Nonempty (SieveSeparation (P n) (C₁ n) (D₀ n)
      (polignacTester h) (L n) (U n)) ∧
      adv (polignacTester h) (C₁ n) (D₀ n) < L n / (C₁ n).card - U n / (D₀ n).card) :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2 * h)}.Infinite := by
  simpa only [one_mul] using infinitely_often_rci_implies_infinite_shifted_primes 1 (2 * h) hx hp hf

theorem infinitely_often_rci_implies_sophie_germain
    (hx : Tendsto X atTop atTop) (hp : ∀ n, ∀ p ∈ P n, Nat.Prime p ∧ X n ≤ p)
    (hf : ∃ᶠ n in atTop, Nonempty (SieveSeparation (P n) (C₁ n) (D₀ n)
      sophieGermainTester (L n) (U n)) ∧
      adv sophieGermainTester (C₁ n) (D₀ n) < L n / (C₁ n).card - U n / (D₀ n).card) :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime (2 * p + 1)}.Infinite := by
  exact infinitely_often_rci_implies_infinite_shifted_primes 2 1 hx hp hf

end
end RciGoldbach
