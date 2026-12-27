import Conjectures.Erdos.Ms24NonsplitGrenieMolteniShortWindowV2
import NonSplitAllGenusTwist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-!
Community glue assembly bridging the verified pure-Mathlib theorem
`Conjectures.Erdos.Ms24NonsplitGrenieMolteniShortWindowV2` directly into
`NonSplitAllGenusTwist.Window.{Endpoints, lower, witness}` and
`NonSplitAllGenusTwist.nonSplit_all_genus_prime_twist`.
-/

noncomputable section
namespace NonSplitAllGenusTwist.Community

private lemma theta_eq_sum_ite (N : ℕ) (C : ℕ → Prop) (t : ℕ) :
    let := Classical.propDecidable
    NonSplitAllGenusTwist.Window.theta N C t =
      (Finset.range (t + 1)).sum (fun q =>
        if Nat.Prime q ∧ ¬ q ∣ N ∧ C q then Real.log (q : ℝ) else 0) := by
  let := Classical.propDecidable
  unfold NonSplitAllGenusTwist.Window.theta NonSplitAllGenusTwist.Window.primes
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : Nat.Prime q ∧ ¬ q ∣ N ∧ C q <;> simp [h]

/-- Dedekind different discriminant-to-conductor bound for any finite set `S`
of primes dividing `N` with ramification indices `e p ∣ n`. -/
theorem dedekind_different_disc_bound (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n)
    (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ N)
    (he : ∀ p ∈ S, 1 ≤ e p ∧ e p ∣ n) :
    S.sum (fun p => (1 - 1 / (e p : ℝ) + (padicValNat p (e p) : ℝ)) * Real.log (p : ℝ)) ≤
      Real.log (N : ℝ) + Real.log (n : ℝ) := by
  exact Conjectures.Erdos.Ms24NonsplitGrenieMolteniShortWindowV2.1 N n hN hn S e hS he

/-- Prime-power and excluded-prime deletion bound on `t ∈ {X, 2*X}`,
restated directly in terms of `NonSplitAllGenusTwist.Window.theta`. -/
theorem prime_power_and_excluded_prime_deletion (N X : ℕ) (hN : 2 ≤ N) (hX : 2 ≤ X)
    (C Cpow : ℕ → Prop) (hagree : ∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p))
    (t : ℕ) (ht : t = X ∨ t = 2 * X) :
    let := Classical.propDecidable
    let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
      if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
      then Real.log (m.minFac : ℝ) else 0)
    0 ≤ ψC - NonSplitAllGenusTwist.Window.theta N C t ∧
    ψC - NonSplitAllGenusTwist.Window.theta N C t ≤
      Real.sqrt (t : ℝ) * Real.log (t : ℝ) + Real.log (N : ℝ) ∧
    ψC - NonSplitAllGenusTwist.Window.theta N C t ≤
      2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ) := by
  let := Classical.propDecidable
  have h := Conjectures.Erdos.Ms24NonsplitGrenieMolteniShortWindowV2.2.1 N X hN hX C Cpow hagree t ht
  have heq := theta_eq_sum_ite N C t
  dsimp only at h ⊢
  rw [heq]
  exact h

/-- Explicit Grenié–Molteni Theorem 1.1 constant normalization bounds. -/
theorem gm_constants_normalized (N n X : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n) (hX : 2 ≤ X)
    (hsize : (1000 * (n : ℝ)) ^ 2 * NonSplitAllGenusTwist.Window.height N X ^ 4 ≤ (X : ℝ)) :
    let B : ℝ := NonSplitAllGenusTwist.Window.height N X
    n ≤ X ∧
    Real.log (N : ℝ) + Real.log (n : ℝ) ≤ B ∧
    Real.sqrt (2 * (X : ℝ)) *
      ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ)) +
      (n : ℝ) * (2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) + Real.log (N : ℝ)) ≤
      100 * (n : ℝ) * Real.sqrt (X : ℝ) * B ^ 2 := by
  have h := Conjectures.Erdos.Ms24NonsplitGrenieMolteniShortWindowV2.2.2 N n X hN hn hX hsize
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Discharge `NonSplitAllGenusTwist.Window.Endpoints` directly from the
Grenié–Molteni Theorem 1.1 normalized prime-power error bound at `t ∈ {X, 2*X}`. -/
theorem endpoints_of_grenie_molteni (N n X : ℕ) (δ : ℝ) (C Cpow : ℕ → Prop)
    (hN : 2 ≤ N) (hn : 1 ≤ n) (hX : 2 ≤ X) (hδ : 1 / (n : ℝ) ≤ δ)
    (hagree : ∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p))
    (hsize : (1000 * (n : ℝ)) ^ 2 * NonSplitAllGenusTwist.Window.height N X ^ 4 ≤ (X : ℝ))
    (hgm : ∀ t : ℕ, t = X ∨ t = 2 * X →
      let := Classical.propDecidable
      let B : ℝ := NonSplitAllGenusTwist.Window.height N X
      let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
        if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
        then Real.log (m.minFac : ℝ) else 0)
      |ψC / δ - (t : ℝ)| ≤
        Real.sqrt (2 * (X : ℝ)) *
          ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ))) :
    NonSplitAllGenusTwist.Window.Endpoints N n X δ C := by
  let := Classical.propDecidable
  intro t ht
  have h := (Conjectures.Erdos.Ms24NonsplitGrenieMolteniShortWindowV2.2.2
    N n X hN hn hX hsize).2.2.2 δ hδ C Cpow hagree t ht (hgm t ht)
  rw [theta_eq_sum_ite N C t]
  exact h

/-- Direct short-window prime count lower bound and witness from Grenié–Molteni
Theorem 1.1 via `NonSplitAllGenusTwist.Window.{lower, witness}`. -/
theorem window_lower_and_witness_of_gm (N n X : ℕ) (δ : ℝ) (C Cpow : ℕ → Prop)
    (hN : 2 ≤ N) (hn : 1 ≤ n) (hX : 2 ≤ X) (hδ : 1 / (n : ℝ) ≤ δ)
    (hagree : ∀ p : ℕ, Nat.Prime p → (Cpow p ↔ C p))
    (hsize : (1000 * (n : ℝ)) ^ 2 * NonSplitAllGenusTwist.Window.height N X ^ 4 ≤ (X : ℝ))
    (hgm : ∀ t : ℕ, t = X ∨ t = 2 * X →
      let := Classical.propDecidable
      let B : ℝ := NonSplitAllGenusTwist.Window.height N X
      let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
        if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow m
        then Real.log (m.minFac : ℝ) else 0)
      |ψC / δ - (t : ℝ)| ≤
        Real.sqrt (2 * (X : ℝ)) *
          ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ))) :
    δ * (X : ℝ) / (2 * Real.log (2 * (X : ℝ))) ≤
      (NonSplitAllGenusTwist.Window.interval N C X).card ∧
    ∃ q ∈ NonSplitAllGenusTwist.Window.interval N C X, C q := by
  have hδpos : 0 < δ := lt_of_lt_of_le (by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity) hδ
  have hends := endpoints_of_grenie_molteni N n X δ C Cpow hN hn hX hδ hagree hsize hgm
  exact ⟨NonSplitAllGenusTwist.Window.lower N n X δ C hX hδpos hsize hends,
    NonSplitAllGenusTwist.Window.witness N n X δ C hX hδpos hsize hends⟩

/-- Flagship closure wiring Grenié–Molteni Theorem 1.1 directly into
`NonSplitAllGenusTwist.nonSplit_all_genus_prime_twist`. -/
theorem nonSplit_all_genus_prime_twist_of_gm
    {P I V : Type} [DecidableEq P] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module NonSplitAllGenusTwist.F V] [DecidableEq V]
    (L : (P → NonSplitAllGenusTwist.F) →ₗ[NonSplitAllGenusTwist.F] V)
    (b : V) (M : Finset P → Matrix I I NonSplitAllGenusTwist.F)
    (s w : ℕ) (small : s + w ≤ 1) (test : NonSplitAllGenusTwist.Block.certified L b M s)
    (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n) (δ : ℝ) (hδ : 1 / (n : ℝ) ≤ δ)
    (C Cpow : Finset P → ℕ → Prop)
    (hagree : ∀ a : Finset P, ∀ p : ℕ, Nat.Prime p → (Cpow a p ↔ C a p))
    (sel rank sha : ℕ → ℕ)
    (loc : ∀ a, L (NonSplitAllGenusTwist.Block.bits a) = b → ∀ q, C a q →
      NonSplitAllGenusTwist.AtPrime (NonSplitAllGenusTwist.Block.nullity (M a)) (sel q) w)
    (kum : ∀ q, sel q = rank q + sha q) :
    ∃ a, L (NonSplitAllGenusTwist.Block.bits a) = b ∧
      (∀ q, C a q → sel q = s + w ∧ ((s + w = 1 → Even (sha q)) →
        rank q = s + w ∧ sha q = 0)) ∧
      ∀ X : ℕ, 2 ≤ X →
        (1000 * (n : ℝ)) ^ 2 * NonSplitAllGenusTwist.Window.height N X ^ 4 ≤ (X : ℝ) →
        (∀ t : ℕ, t = X ∨ t = 2 * X →
          let := Classical.propDecidable
          let B : ℝ := NonSplitAllGenusTwist.Window.height N X
          let ψC : ℝ := (Finset.range (t + 1)).sum (fun m =>
            if ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ m = p ^ k ∧ Cpow a m
            then Real.log (m.minFac : ℝ) else 0)
          |ψC / δ - (t : ℝ)| ≤
            Real.sqrt (2 * (X : ℝ)) *
              ((B / (2 * Real.pi) + 2) * ((n : ℝ) * B) + (B ^ 2 / (8 * Real.pi) + 2) * (n : ℝ))) →
        δ * (X : ℝ) / (2 * Real.log (2 * (X : ℝ))) ≤
          (NonSplitAllGenusTwist.Window.interval N (C a) X).card ∧
        ∃ q ∈ NonSplitAllGenusTwist.Window.interval N (C a) X, sel q = s + w := by
  have hδpos : 0 < δ := lt_of_lt_of_le (by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity) hδ
  obtain ⟨a, ha, hsel, hwin⟩ := NonSplitAllGenusTwist.nonSplit_all_genus_prime_twist
    L b M s w small test N n δ hδpos C sel rank sha loc kum
  refine ⟨a, ha, hsel, ?_⟩
  intro X hX hsize hgm
  exact hwin X hX hsize (endpoints_of_grenie_molteni N n X δ (C a) (Cpow a) hN hn hX hδ (hagree a) hsize hgm)

end NonSplitAllGenusTwist.Community
