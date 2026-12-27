/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucSupportingLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

def stateProb (x y : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => x * y
  | ⟨1, _⟩ => x * (1 - y)
  | ⟨2, _⟩ => (1 - x) * y
  | ⟨3, _⟩ => (1 - x) * (1 - y)

lemma stateProb_pairState (x y : ℝ) (a b : Bool) :
    stateProb x y (pairState a b) = (if a then 1 - x else x) * (if b then 1 - y else y) := by
  cases a <;> cases b <;> rfl

lemma binEnt_le_tangent {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    binEnt p ≤ -p * Real.log t - (1 - p) * Real.log (1 - t) := by
  have h1mt : 0 < 1 - t := by linarith
  by_cases hpz : p = 0
  · subst hpz
    simp only [binEnt_zero, neg_zero, zero_mul, sub_zero, zero_sub, one_mul]
    have hlog : Real.log (1 - t) < 0 := Real.log_neg h1mt (by linarith)
    linarith
  · by_cases hpone : p = 1
    · subst hpone
      simp only [binEnt_one, sub_self, zero_mul, sub_zero, neg_mul, one_mul]
      have hlog : Real.log t < 0 := Real.log_neg ht0 ht1
      linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have h1mp_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (by intro h; exact hpone (by linarith))
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht0 hp_pos)
      have h2 := Real.log_le_sub_one_of_pos (div_pos h1mt h1mp_pos)
      have hm1 := mul_le_mul_of_nonneg_left h1 hp_pos.le
      have hm2 := mul_le_mul_of_nonneg_left h2 h1mp_pos.le
      rw [Real.log_div ht0.ne' hp_pos.ne'] at hm1
      rw [Real.log_div h1mt.ne' h1mp_pos.ne'] at hm2
      have hr1 : p * (t / p - 1) = t - p := by field_simp [hp_pos.ne']
      have hr2 : (1 - p) * ((1 - t) / (1 - p) - 1) = (1 - t) - (1 - p) := by
        field_simp [h1mp_pos.ne']
      rw [binEnt_eq]
      linarith

structure GridSpec (K : ℕ) where
  hK : 2 ≤ K
  nodes : Fin K → ℝ
  err : Fin K → ℝ
  h0 : nodes ⟨0, by omega⟩ = 0
  h1 : nodes ⟨K - 1, by omega⟩ = 1
  hmono : ∀ j : ℕ, (hj : j + 1 < K) → nodes ⟨j, by omega⟩ < nodes ⟨j + 1, hj⟩
  herr_nn : ∀ k : Fin K, 0 ≤ err k
  herr_gap : ∀ j : ℕ, (hj : j + 1 < K) →
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (-nodes ⟨j, by omega⟩ * Real.log t - (1 - nodes ⟨j, by omega⟩) * Real.log (1 - t)) -
        binEnt (nodes ⟨j, by omega⟩) ≤ err ⟨j, by omega⟩ ∧
      (-nodes ⟨j + 1, hj⟩ * Real.log t - (1 - nodes ⟨j + 1, hj⟩) * Real.log (1 - t)) -
        binEnt (nodes ⟨j + 1, hj⟩) ≤ err ⟨j + 1, hj⟩

namespace GridSpec

variable {K : ℕ} (G : GridSpec K)

lemma nodes_le_of_le {a b : Fin K} (hab : a.val ≤ b.val) : G.nodes a ≤ G.nodes b := by
  have haux : ∀ d : ℕ, ∀ j : ℕ, (hj : j + d < K) →
      G.nodes ⟨j, by omega⟩ ≤ G.nodes ⟨j + d, hj⟩ := by
    intro d
    induction d with
    | zero => intro j hj; exact le_rfl
    | succ d ih =>
        intro j hj
        have hstep := (G.hmono (j + d) (by omega)).le
        have hprev := ih j (by omega)
        exact hprev.trans hstep
  have := haux (b.val - a.val) a.val (by omega)
  have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin K) = b := Fin.ext (by dsimp; omega)
  have ha : (⟨a.val, by omega⟩ : Fin K) = a := Fin.ext rfl
  rwa [ha, hb] at this

lemma nodes_nonneg (k : Fin K) : 0 ≤ G.nodes k := by
  rw [← G.h0]
  exact G.nodes_le_of_le (Nat.zero_le _)

lemma nodes_le_one (k : Fin K) : G.nodes k ≤ 1 := by
  rw [← G.h1]
  have hle : k.val ≤ (⟨K - 1, by have := G.hK; omega⟩ : Fin K).val := by
    dsimp; have := k.isLt; omega
  exact G.nodes_le_of_le hle

lemma exists_bracket {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ j : ℕ, ∃ hj : j + 1 < K, G.nodes ⟨j, by omega⟩ ≤ p ∧ p ≤ G.nodes ⟨j + 1, hj⟩ := by
  have haux : ∀ m : ℕ, (hm : m < K) → 0 < m → p ≤ G.nodes ⟨m, hm⟩ →
      ∃ j : ℕ, ∃ hj : j + 1 < K, G.nodes ⟨j, by omega⟩ ≤ p ∧ p ≤ G.nodes ⟨j + 1, hj⟩ := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
        intro hm _ hpm
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨0, hm, by rw [G.h0]; exact hp0, hpm⟩
        · by_cases hle : p ≤ G.nodes ⟨m, by omega⟩
          · exact ih (by omega) (by omega) hle
          · exact ⟨m, hm, le_of_not_ge hle, hpm⟩
  exact haux (K - 1) (by have := G.hK; omega) (by have := G.hK; omega) (by rw [G.h1]; exact hp1)

lemma exists_baryWeights {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ π : Fin K → ℝ,
      (∀ k, 0 ≤ π k) ∧
      (∑ k, π k = 1) ∧
      (∑ k, π k * G.nodes k = p) ∧
      (0 ≤ binEnt p - ∑ k, π k * binEnt (G.nodes k)) ∧
      (binEnt p - ∑ k, π k * binEnt (G.nodes k) ≤ ∑ k, π k * G.err k) := by
  rcases G.exists_bracket hp0 hp1 with ⟨j, hj, hlo, hhi⟩
  let jl : Fin K := ⟨j, by omega⟩
  let jr : Fin K := ⟨j + 1, hj⟩
  have hne : jl ≠ jr := fun h => by have := congrArg Fin.val h; dsimp [jl, jr] at this; omega
  have hlt : G.nodes jl < G.nodes jr := G.hmono j hj
  have hden : 0 < G.nodes jr - G.nodes jl := by linarith
  let α : ℝ := (G.nodes jr - p) / (G.nodes jr - G.nodes jl)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
  have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
  let π : Fin K → ℝ := fun k => if k = jl then α else if k = jr then 1 - α else 0
  have hsum_f : ∀ f : Fin K → ℝ, ∑ k : Fin K, π k * f k = α * f jl + (1 - α) * f jr := by
    intro f
    have hsplit : ∀ k : Fin K, π k * f k =
        (if k = jl then α * f jl else 0) + (if k = jr then (1 - α) * f jr else 0) := by
      intro k
      dsimp only [π]
      by_cases h1 : k = jl
      · subst h1; simp [hne]
      · by_cases h2 : k = jr
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum1 : ∑ k : Fin K, π k = 1 := by
    have := hsum_f (fun _ => 1)
    simp only [mul_one] at this
    linarith
  have hmean : ∑ k : Fin K, π k * G.nodes k = p := by
    rw [hsum_f]
    simp only [α]
    field_simp [hden.ne']; ring
  have hconc : ∑ k : Fin K, π k * binEnt (G.nodes k) ≤ binEnt p := by
    rw [hsum_f]
    have hc := binEnt_concaveOn.2 ⟨G.nodes_nonneg jl, G.nodes_le_one jl⟩
      ⟨G.nodes_nonneg jr, G.nodes_le_one jr⟩ hα0 (show 0 ≤ 1 - α by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    have harg : α * G.nodes jl + (1 - α) * G.nodes jr = p := by
      rw [← hsum_f]; exact hmean
    rwa [harg] at hc
  rcases G.herr_gap j hj with ⟨t, ⟨ht0, ht1⟩, hgapl, hgapr⟩
  have hupper : binEnt p - ∑ k : Fin K, π k * binEnt (G.nodes k) ≤ ∑ k : Fin K, π k * G.err k := by
    rw [hsum_f (fun k => binEnt (G.nodes k)), hsum_f G.err]
    have htan := binEnt_le_tangent hp0 hp1 ht0 ht1
    have harg : α * G.nodes jl + (1 - α) * G.nodes jr = p := by
      rw [← hsum_f]; exact hmean
    have haff : -p * Real.log t - (1 - p) * Real.log (1 - t) =
        α * (-G.nodes jl * Real.log t - (1 - G.nodes jl) * Real.log (1 - t)) +
        (1 - α) * (-G.nodes jr * Real.log t - (1 - G.nodes jr) * Real.log (1 - t)) := by
      rw [← harg]; ring
    have hl := mul_le_mul_of_nonneg_left hgapl hα0
    have hr := mul_le_mul_of_nonneg_left hgapr (by linarith : 0 ≤ 1 - α)
    linarith
  refine ⟨π, ?_, hsum1, hmean, by linarith, hupper⟩
  intro k; dsimp only [π]; split_ifs <;> linarith

noncomputable def baryW (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Fin K → ℝ :=
  Classical.choose (G.exists_baryWeights hp0 hp1)

lemma baryW_spec {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ k, 0 ≤ G.baryW p hp0 hp1 k) ∧
    (∑ k, G.baryW p hp0 hp1 k = 1) ∧
    (∑ k, G.baryW p hp0 hp1 k * G.nodes k = p) ∧
    (0 ≤ binEnt p - ∑ k, G.baryW p hp0 hp1 k * binEnt (G.nodes k)) ∧
    (binEnt p - ∑ k, G.baryW p hp0 hp1 k * binEnt (G.nodes k) ≤
      ∑ k, G.baryW p hp0 hp1 k * G.err k) :=
  Classical.choose_spec (G.exists_baryWeights hp0 hp1)

end GridSpec

end FranklUnionClosedEntropy
