/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucConditioning

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

namespace FinDist
variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
lemma log_sum_grouped [DecidableEq β] (p B : α → ℝ) (φ : α → β)
    (hp : ∀ a, 0 ≤ p a) (hB : ∀ a, 0 < B a) :
    (∑ b : β,
      let P := ∑ a, if φ a = b then p a else 0
      let BB := ∑ a, if φ a = b then B a else 0
      if P = 0 then 0 else P * Real.log (P / BB)) ≤
    ∑ a : α, if p a = 0 then 0 else p a * Real.log (p a / B a) := by
  have hsplit : ∑ a : α, (if p a = 0 then 0 else p a * Real.log (p a / B a)) =
      ∑ b : β, ∑ a : α, if φ a = b then
        (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by simp
  rw [hsplit]
  refine Finset.sum_le_sum fun b _ => ?_
  set P := ∑ a : α, if φ a = b then p a else 0
  set BB := ∑ a : α, if φ a = b then B a else 0
  by_cases hP : P = 0
  · simp only [hP, ↓reduceIte]
    have ha0 : ∀ a, φ a = b → p a = 0 := by
      intro a ha
      have hle : p a ≤ P := by
        calc p a = (if φ a = b then p a else 0) := by simp [ha]
          _ ≤ ∑ a' : α, if φ a' = b then p a' else 0 :=
            Finset.single_le_sum (f := fun a' => if φ a' = b then p a' else 0)
              (fun a' _ => by split_ifs; exact hp a'; exact le_rfl) (Finset.mem_univ a)
      linarith [hp a]
    have hzero : ∑ a : α, (if φ a = b then (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2
      · rfl
      · exact absurd (ha0 a h1) h2
      · rfl
    linarith
  · simp only [hP, ↓reduceIte]
    have hP_nonneg : 0 ≤ P :=
      Finset.sum_nonneg fun a _ => by split_ifs; exact hp a; exact le_rfl
    have hP_pos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP)
    have hex : ∃ a, φ a = b ∧ 0 < p a := by
      by_contra hnone
      push Not at hnone
      have : P = 0 := Finset.sum_eq_zero fun a _ => by
        split_ifs with ha
        · exact le_antisymm (hnone a ha) (hp a)
        · rfl
      exact hP this
    rcases hex with ⟨a0, ha0, _⟩
    have hBB_pos : 0 < BB := by
      have hle : B a0 ≤ BB := by
        calc B a0 = (if φ a0 = b then B a0 else 0) := by simp [ha0]
          _ ≤ ∑ a : α, if φ a = b then B a else 0 :=
            Finset.single_le_sum (f := fun a => if φ a = b then B a else 0)
              (fun a _ => by split_ifs; exact (hB a).le; exact le_rfl) (Finset.mem_univ a0)
      linarith [hB a0]
    have hterm : ∀ a : α,
        (if φ a = b then (if p a = 0 then 0 else p a * Real.log (P * B a / (BB * p a))) else 0) ≤
        (if φ a = b then P / BB * B a - p a else 0) := by
      intro a
      have hBa : 0 < B a := hB a
      split_ifs with ha hpa
      · rw [hpa, sub_zero]; positivity
      · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
        have harg : 0 < P * B a / (BB * p a) := by positivity
        have hlog := Real.log_le_sub_one_of_pos harg
        have hmul := mul_le_mul_of_nonneg_left hlog hpa_pos.le
        have hR : p a * (P * B a / (BB * p a) - 1) = P / BB * B a - p a := by
          field_simp [hBB_pos.ne', hpa_pos.ne']
        linarith
      · exact le_rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hterm a
    have hRHS : ∑ a : α, (if φ a = b then P / BB * B a - p a else 0) = 0 := by
      have h1 : ∀ a : α, (if φ a = b then P / BB * B a - p a else 0) =
          P / BB * (if φ a = b then B a else 0) - (if φ a = b then p a else 0) := fun a => by
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change P / BB * BB - P = 0
      field_simp [hBB_pos.ne']; ring
    have hLHS : ∑ a : α, (if φ a = b then (if p a = 0 then 0 else p a * Real.log (P * B a / (BB * p a))) else 0) =
        P * Real.log (P / BB) -
          ∑ a : α, if φ a = b then (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0 := by
      have h1 : ∀ a : α,
          (if φ a = b then (if p a = 0 then 0 else p a * Real.log (P * B a / (BB * p a))) else 0) =
          (if φ a = b then p a else 0) * Real.log (P / BB) -
          (if φ a = b then (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0) := by
        intro a
        split_ifs with ha hpa
        · simp [hpa]
        · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
          have hdiv : P * B a / (BB * p a) = (P / BB) / (p a / B a) := by
            field_simp [hBB_pos.ne', hpa_pos.ne', (hB a).ne']
          rw [hdiv, Real.log_div (div_pos hP_pos hBB_pos).ne' (div_pos hpa_pos (hB a)).ne']
          ring
        · ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    linarith

def prefMask {σ : Type*} [Inhabited σ] {n : ℕ} (i : ℕ) (w : Fin n → σ) : Fin n → σ :=
  fun j => if j.val < i then w j else default

lemma prefMask_zero {σ : Type*} [Inhabited σ] {n : ℕ} (w : Fin n → σ) :
    prefMask 0 w = fun _ => default := by
  funext j; simp [prefMask]

lemma prefMask_full {σ : Type*} [Inhabited σ] {n : ℕ} (w : Fin n → σ) :
    prefMask n w = w := by
  funext j; simp [prefMask, j.isLt]

lemma prefMask_map_comm {σ τ : Type*} [Inhabited σ] [Inhabited τ] {n : ℕ}
    (i : ℕ) (g : σ → τ) (w : Fin n → σ) :
    prefMask i (fun j => g (w j)) =
      (fun u : Fin n → σ => fun j : Fin n => if j.val < i then g (u j) else default) (prefMask i w) := by
  funext j
  simp only [prefMask]
  split_ifs <;> rfl

lemma H_prefMask_succ {σ : Type*} [Fintype σ] [DecidableEq σ] [Inhabited σ] {n : ℕ}
    (μ : FinDist Ω) (X : Ω → (Fin n → σ)) (i : Fin n) :
    H μ (fun ω => prefMask (i.val + 1) (X ω)) =
    H μ (fun ω => prefMask i.val (X ω)) +
      Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) := by
  rw [← H_pair_eq]
  apply le_antisymm
  · have h1 : (fun ω => prefMask (i.val + 1) (X ω)) =
        (fun p : σ × (Fin n → σ) => Function.update p.2 i p.1) ∘
          (fun ω => (X ω i, prefMask i.val (X ω))) := by
      funext ω j
      simp only [Function.comp_apply, prefMask, Function.update]
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp only [hj, ↓reduceDIte]
        split_ifs with h1 h2 <;> first | rfl | omega
    rw [h1]
    exact H_comp_le μ _ _
  · have h2 : (fun ω => (X ω i, prefMask i.val (X ω))) =
        (fun u : Fin n → σ => (u i, prefMask i.val u)) ∘
          (fun ω => prefMask (i.val + 1) (X ω)) := by
      funext ω
      simp only [Function.comp_apply]
      apply Prod.ext
      · simp [prefMask]
      · funext j; simp only [prefMask]
        split_ifs with h1 h2 <;> first | rfl | omega
    rw [h2]
    exact H_comp_le μ _ _

lemma H_word_chain_rule {σ : Type*} [Fintype σ] [DecidableEq σ] [Inhabited σ] {n : ℕ}
    (μ : FinDist Ω) (X : Ω → (Fin n → σ)) :
    H μ X = ∑ i : Fin n, Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) := by
  have haux : ∀ k : ℕ, (hk : k ≤ n) →
      H μ (fun ω => prefMask k (X ω)) =
        ∑ i : Fin n, if i.val < k then
          Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [prefMask_zero, H_const, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    | succ k ih =>
        intro hk
        let ik : Fin n := ⟨k, hk⟩
        have hstep := H_prefMask_succ μ X ik
        rw [hstep, ih (Nat.le_of_succ_le hk)]
        have hsplit : ∀ i : Fin n,
            (if i.val < k + 1 then
              Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0) =
            (if i.val < k then
              Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0) +
            (if i = ik then
              Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0) := by
          intro i
          by_cases hlt : i.val < k
          · have hne : i ≠ ik := fun h => by
              have : i.val = k := congrArg Fin.val h
              omega
            have hlt1 : i.val < k + 1 := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : i = ik
            · subst heq; simp [ik]
            · have hne : i.val ≠ k := fun h => heq (Fin.ext h)
              have hnot1 : ¬ i.val < k + 1 := by omega
              simp [hlt, hnot1, heq]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
  have hfull := haux n le_rfl
  simpa [prefMask_full] using hfull

end FinDist

end FranklUnionClosedEntropy
