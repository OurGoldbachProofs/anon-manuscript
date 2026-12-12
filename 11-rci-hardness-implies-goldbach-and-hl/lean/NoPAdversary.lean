import FullHardyLittlewood

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RciGoldbach

noncomputable section
open Finset

section
variable {P C₁ D₀ : Finset ℕ} {w w₀ f : ℕ → ℝ} {δ ε₀ : ℝ}

theorem no_p_adversary_expectation_floor (hd : Disjoint P C₁)
    (hc : 0 < totalWeight C₁ w) (hp : ∀ p ∈ P, f p = -1)
    (hCons : (1 - δ) * totalWeight (P ∪ C₁) w ≤ ∑ m ∈ P ∪ C₁, w m * (1 + f m)) :
    (totalWeight P w - δ * totalWeight (P ∪ C₁) w) / totalWeight C₁ w ≤
      wExpect C₁ w f := by
  have e := wSum_eq_of_zero_on_primes w (fun m => 1 + f m) hd
    (fun p h => by simp [hp p h])
  change _ ≤ wSum (P ∪ C₁) w (fun m => 1 + f m) at hCons
  rw [← e, wSum] at hCons
  simp only [mul_add, mul_one, sum_add_distrib] at hCons
  change _ ≤ totalWeight C₁ w + wSum C₁ w f at hCons
  apply div_le_div_of_nonneg_right _ hc.le
  linarith only [hCons, totalWeight_disjUnion w hd]

theorem no_p_adversary_selberg_one_third (hd : Disjoint P C₁)
    (ht : 0 < totalWeight (P ∪ C₁) w)
    (hw : totalWeight P w = (1 / 4 : ℝ) * totalWeight (P ∪ C₁) w)
    (hp : ∀ p ∈ P, f p = -1)
    (hCons : (1 - δ) * totalWeight (P ∪ C₁) w ≤ ∑ m ∈ P ∪ C₁, w m * (1 + f m)) :
    1 / 3 - (4 / 3) * δ ≤ wExpect C₁ w f := by
  have he : totalWeight C₁ w = 3 / 4 * totalWeight (P ∪ C₁) w := by
    linarith only [hw, totalWeight_disjUnion w hd]
  have hc : 0 < totalWeight C₁ w := by rw [he]; positivity
  apply le_trans _ (no_p_adversary_expectation_floor hd hc hp hCons)
  rw [le_div_iff₀ hc, he, hw]
  exact le_of_eq (by ring)

theorem no_p_adversary_selberg_exact (hd : Disjoint P C₁)
    (ht : 0 < totalWeight (P ∪ C₁) w)
    (hw : totalWeight P w = (1 / 4 : ℝ) * totalWeight (P ∪ C₁) w)
    (hp : ∀ p ∈ P, f p = -1)
    (hCons : totalWeight (P ∪ C₁) w ≤ ∑ m ∈ P ∪ C₁, w m * (1 + f m)) :
    1 / 3 ≤ wExpect C₁ w f := by
  simpa using no_p_adversary_selberg_one_third (δ := 0) hd ht hw hp (by simpa using hCons)

theorem no_p_adversary_eh_one (hd : Disjoint P C₁)
    (hc : 0 < totalWeight C₁ w) (hw : totalWeight P w = totalWeight C₁ w)
    (hp : ∀ p ∈ P, f p = -1)
    (hCons : (1 - δ) * totalWeight (P ∪ C₁) w ≤ ∑ m ∈ P ∪ C₁, w m * (1 + f m)) :
    1 - 2 * δ ≤ wExpect C₁ w f := by
  apply le_trans _ (no_p_adversary_expectation_floor hd hc hp hCons)
  rw [le_div_iff₀ hc, totalWeight_disjUnion w hd, hw]
  exact le_of_eq (by ring)

theorem no_p_adversary_eh_exact (hd : Disjoint P C₁)
    (hc : 0 < totalWeight C₁ w) (hw : totalWeight P w = totalWeight C₁ w)
    (hp : ∀ p ∈ P, f p = -1)
    (hCons : totalWeight (P ∪ C₁) w ≤ ∑ m ∈ P ∪ C₁, w m * (1 + f m)) :
    1 ≤ wExpect C₁ w f := by
  simpa using no_p_adversary_eh_one (δ := 0) hd hc hw hp (by simpa using hCons)

theorem no_p_adversary_distinguishing_gap (hd : Disjoint P C₁)
    (hc : 0 < totalWeight C₁ w) (hp : ∀ p ∈ P, f p = -1)
    (hCons : (1 - δ) * totalWeight (P ∪ C₁) w ≤ ∑ m ∈ P ∪ C₁, w m * (1 + f m))
    (h₀ : |wExpect D₀ w₀ f| ≤ ε₀) :
    (totalWeight P w - δ * totalWeight (P ∪ C₁) w) / totalWeight C₁ w - ε₀ ≤
      |wExpect C₁ w f - wExpect D₀ w₀ f| :=
  (sub_le_sub (no_p_adversary_expectation_floor hd hc hp hCons)
    ((le_abs_self _).trans h₀)).trans (le_abs_self _)

def liouvilleReal (m : ℕ) : ℝ := (-1 : ℝ) ^ m.primeFactorsList.length

abbrev evenOmegaTester (m : ℕ) : Prop := Even m.primeFactorsList.length

theorem liouvilleReal_prime {p : ℕ} (hp : Nat.Prime p) : liouvilleReal p = -1 := by
  simp [liouvilleReal, Nat.primeFactorsList_prime hp]

theorem liouvilleReal_abs_eq_one (m : ℕ) : |liouvilleReal m| = 1 := by
  simp [liouvilleReal, abs_pow]

theorem liouville_composite_expectation (hd : Disjoint P C₁) (hc : C₁.Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) :
    uExpect C₁ liouvilleReal =
      (((P ∪ C₁).card : ℝ) * uExpect (P ∪ C₁) liouvilleReal + P.card) / C₁.card := by
  have hn : (0 : ℝ) < (P ∪ C₁).card := Nat.cast_pos.mpr (hc.mono subset_union_right).card_pos
  have he : ∑ p ∈ P, liouvilleReal p = -(P.card : ℝ) := by
    rw [sum_congr rfl (g := fun _ => (-1 : ℝ)) (fun p h => liouvilleReal_prime (hp p h))]
    simp
  unfold uExpect
  rw [mul_div_cancel₀ _ hn.ne', sum_union hd, he]
  ring

theorem liouville_parity_bias_gap (hd : Disjoint P C₁) (hc : C₁.Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (D₀ : Finset ℕ) :
    uExpect C₁ liouvilleReal - uExpect D₀ liouvilleReal =
      (((P ∪ C₁).card : ℝ) * uExpect (P ∪ C₁) liouvilleReal + P.card) / C₁.card -
        uExpect D₀ liouvilleReal := by rw [liouville_composite_expectation hd hc hp]

theorem prob_evenOmega_eq {S : Finset ℕ} (hs : S.Nonempty) :
    prob S evenOmegaTester = (1 + uExpect S liouvilleReal) / 2 := by
  have he : (∑ m ∈ S, liouvilleReal m) = 2 * (hits S evenOmegaTester : ℝ) - S.card := by
    have point (m : ℕ) :
        liouvilleReal m = (if evenOmegaTester m then (2 : ℝ) else 0) - 1 := by
      rw [liouvilleReal, neg_one_pow_eq_ite]
      unfold evenOmegaTester
      split <;> norm_num
    simp_rw [point]
    rw [sum_sub_distrib, ← sum_filter]
    simp [hits, mul_comm]
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
  rw [prob, uExpect, he]
  field_simp
  ring

theorem evenOmega_adv_eq_half_liouville_gap (hc : C₁.Nonempty) (hd : D₀.Nonempty) :
    adv evenOmegaTester C₁ D₀ = |uExpect C₁ liouvilleReal - uExpect D₀ liouvilleReal| / 2 := by
  rw [adv, prob_evenOmega_eq hc, prob_evenOmega_eq hd, ← sub_div, add_sub_add_left_eq_sub,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

end

theorem disjoint_sampler_inverter_recovers_bit {α : Type*} {G₀ G₁ : α → ℕ}
    (hd : ∀ r₀ r₁, G₀ r₀ ≠ G₁ r₁) {b b' : Bool} {r r' : α}
    (h : (if b' then G₁ r' else G₀ r') = (if b then G₁ r else G₀ r)) : b' = b := by
  cases b <;> cases b' <;> simp_all [Ne.symm (hd r r'), hd r' r]

section
variable {N : ℕ} (G₀ G₁ : Fin N → ℕ) (inv : ℕ → Bool × Fin N)

def validInverse (m : ℕ) : Prop :=
  (if (inv m).1 then G₁ (inv m).2 else G₀ (inv m).2) = m

open scoped Classical in
def inversionSuccess (m : ℕ) : ℝ := if validInverse G₀ G₁ inv m then 1 else 0

/- Acceptance probability with a fair coin on failed verification. -/
open scoped Classical in
def inverterTest (m : ℕ) : ℝ :=
  if validInverse G₀ G₁ inv m then (if (inv m).1 then 1 else 0) else 1 / 2

def seedMean (G : Fin N → ℕ) (f : ℕ → ℝ) : ℝ := (∑ r, f (G r)) / N

theorem disjoint_sampler_inverter_advantage (hn : 0 < N)
    (hd : ∀ r₀ r₁, G₀ r₀ ≠ G₁ r₁) :
    |seedMean G₁ (inverterTest G₀ G₁ inv) - seedMean G₀ (inverterTest G₀ G₁ inv)| =
    (seedMean G₁ (inversionSuccess G₀ G₁ inv) + seedMean G₀ (inversionSuccess G₀ G₁ inv)) / 2 := by
  have point (r : Fin N) :
      inverterTest G₀ G₁ inv (G₁ r) - inverterTest G₀ G₁ inv (G₀ r) =
      (inversionSuccess G₀ G₁ inv (G₁ r) + inversionSuccess G₀ G₁ inv (G₀ r)) / 2 := by
    have ht (h : validInverse G₀ G₁ inv (G₁ r)) : (inv (G₁ r)).1 = true :=
      disjoint_sampler_inverter_recovers_bit hd (b := true) (r := r) (r' := (inv (G₁ r)).2) h
    have hf (h : validInverse G₀ G₁ inv (G₀ r)) : (inv (G₀ r)).1 = false :=
      disjoint_sampler_inverter_recovers_bit hd (b := false) (r := r) (r' := (inv (G₀ r)).2) h
    unfold inverterTest inversionSuccess
    by_cases h₁ : validInverse G₀ G₁ inv (G₁ r) <;>
      by_cases h₀ : validInverse G₀ G₁ inv (G₀ r) <;> norm_num [h₁, h₀, ht, hf]
  unfold seedMean
  rw [← sub_div, ← sum_sub_distrib]
  simp_rw [point]
  rw [← Finset.sum_div, sum_add_distrib, abs_of_nonneg]
  · ring
  · have hpos (m : ℕ) : 0 ≤ inversionSuccess G₀ G₁ inv m := by
      unfold inversionSuccess
      split <;> norm_num
    exact div_nonneg (div_nonneg (add_nonneg (sum_nonneg fun _ _ => hpos _)
      (sum_nonneg fun _ _ => hpos _)) (by norm_num)) (Nat.cast_pos.mpr hn).le

end

theorem sharpness_counterexample :
    let P : Finset ℕ := {3}
    let C₁ : Finset ℕ := {9, 15}
    let D₀ : Finset ℕ := {6, 10}
    let A := fun m : ℕ => m = 9 ∨ m = 6
    SieveSeparation P C₁ D₀ A 1 1 ∧ (∀ p ∈ P, Nat.Prime p) ∧
    (∀ c ∈ C₁, ¬ Nat.Prime c) ∧ (∀ c ∈ D₀, ¬ Nat.Prime c) ∧
    hits P A = 0 ∧ (1 : ℝ) / C₁.card = 1 / D₀.card ∧ adv A C₁ D₀ = 0 := by
  dsimp only
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_⟩, by decide, by decide, by decide,
    by decide, ?_, ?_⟩ <;> norm_num [adv, prob, hits, filter_insert, filter_singleton]

theorem positive_witness_nonvacuous :
    let P : Finset ℕ := {3}
    let C₁ : Finset ℕ := {9, 15}
    let D₀ : Finset ℕ := {6, 10}
    let A := fun m : ℕ => m = 3 ∨ m = 9
    SieveSeparation P C₁ D₀ A 2 1 ∧ (∀ p ∈ P, Nat.Prime p) ∧
    (∀ c ∈ C₁, ¬ Nat.Prime c) ∧ (∀ c ∈ D₀, ¬ Nat.Prime c) ∧
    hits P A = 1 ∧ 0 < hits P A ∧ (2 : ℝ) / C₁.card > 1 / D₀.card := by
  dsimp only
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_⟩, by decide, by decide, by decide,
    by decide, by decide, ?_⟩ <;> norm_num [adv, prob, hits, filter_insert, filter_singleton]

/-- The sampler interface keeps repeated seeds and outputs in the probability law. -/
structure BachKalaiSampler (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) where
  sample : Fin N → ℕ
  seeds : 0 < N
  support : ∀ r, sample r ∈ S
  law : ∀ f : ℕ → ℝ, seedMean sample f = wExpect S w f

theorem sampled_inverter_advantage {N : ℕ} {C D : Finset ℕ} {w v : ℕ → ℝ}
    (g₀ : BachKalaiSampler N D v) (g₁ : BachKalaiSampler N C w)
    (hd : Disjoint D C) (inv : ℕ → Bool × Fin N) :
    |wExpect C w (inverterTest g₀.sample g₁.sample inv) -
      wExpect D v (inverterTest g₀.sample g₁.sample inv)| =
    (wExpect C w (inversionSuccess g₀.sample g₁.sample inv) +
      wExpect D v (inversionSuccess g₀.sample g₁.sample inv)) / 2 := by
  simp_rw [← g₀.law, ← g₁.law]
  apply disjoint_sampler_inverter_advantage _ _ _ g₀.seeds
  intro r s e
  exact disjoint_left.mp hd (g₀.support r) (e.symm ▸ g₁.support s)

/-- External evaluation and cost model for primality on binary inputs. -/
structure AKS where
  test : ℕ → Bool
  correct : ∀ m, test m = true ↔ Nat.Prime m
  cost : ℕ → ℕ
  degree : ℕ
  factor : ℕ
  bound : ∀ m, cost m ≤ factor * (Nat.log2 m + 1) ^ degree

theorem aks_linear_shift (alg : AKS) (a b m : ℕ) :
    (alg.test (a * m + b) = true ↔ linearShiftTester a b m) ∧
    alg.cost (a * m + b) ≤ alg.factor * (Nat.log2 (a * m + b) + 1) ^ alg.degree :=
  ⟨alg.correct _, alg.bound _⟩

end
end RciGoldbach
