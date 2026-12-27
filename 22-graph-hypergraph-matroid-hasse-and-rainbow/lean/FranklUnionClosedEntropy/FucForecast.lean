/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucReceipts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n : ℕ}

noncomputable def pastDist (μ : FinDist (Word n)) (i : Fin n) : FinDist (Word n) :=
  μ.map (FinDist.prefMask i.val)

noncomputable def omitForecast (μ : FinDist (Word n)) (i : Fin n) (p : Word n) : ℝ :=
  if hp : 0 < (pastDist μ i).p p then
    (FinDist.condDist μ (fun x => x i) (FinDist.prefMask i.val) p hp).p false
  else 0

lemma omitForecast_nonneg (μ : FinDist (Word n)) (i : Fin n) (p : Word n) :
    0 ≤ omitForecast μ i p := by
  unfold omitForecast
  split_ifs with hp
  · exact (FinDist.condDist _ _ _ _ hp).nonneg false
  · exact le_rfl

lemma omitForecast_le_one (μ : FinDist (Word n)) (i : Fin n) (p : Word n) :
    omitForecast μ i p ≤ 1 := by
  unfold omitForecast
  split_ifs with hp
  · exact (FinDist.condDist _ _ _ _ hp).le_one false
  · norm_num

lemma mean_omitForecast (μ : FinDist (Word n)) (i : Fin n) :
    ∑ p : Word n, (pastDist μ i).p p * omitForecast μ i p =
      (μ.map (fun x => x i)).p false := by
  have hterm : ∀ p : Word n,
      (pastDist μ i).p p * omitForecast μ i p =
        (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p) := by
    intro p
    unfold omitForecast
    split_ifs with hp
    · simp only [FinDist.condDist, pastDist]
      exact mul_div_cancel₀ _ hp.ne'
    · have hp0 : (pastDist μ i).p p = 0 :=
        le_antisymm (le_of_not_gt hp) ((pastDist μ i).nonneg p)
      rw [hp0, zero_mul]
      have hle : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p) ≤ (pastDist μ i).p p := by
        simp only [FinDist.map, pastDist]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (Prod.mk.inj h1).2 h2
        · exact μ.nonneg x
        · exact le_rfl
      linarith [(μ.map (fun x => (x i, FinDist.prefMask i.val x))).nonneg (false, p)]
  simp_rw [hterm, FinDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ p : Word n, (if (x i, FinDist.prefMask i.val x) = (false, p) then μ.p x else 0)
      = ∑ p : Word n, if FinDist.prefMask i.val x = p then (if x i = false then μ.p x else 0) else 0 :=
        Finset.sum_congr rfl fun p _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
    _ = if x i = false then μ.p x else 0 := by simp

lemma e_site_eq_sum_binEnt (μ : FinDist (Word n)) (i : Fin n) :
    e_site μ i = ∑ p : Word n, (pastDist μ i).p p * binEnt (omitForecast μ i p) := by
  unfold e_site
  rw [FinDist.Hcond_eq_sum_condDist]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (if hp : 0 < (pastDist μ i).p p then
      (pastDist μ i).p p * (FinDist.condDist μ (fun x => x i) (FinDist.prefMask i.val) p hp).ent else 0) = _
  split_ifs with hp
  · rw [FinDist.ent_bool]
    simp [omitForecast, hp]
  · have hp0 : (pastDist μ i).p p = 0 := le_antisymm (le_of_not_gt hp) ((pastDist μ i).nonneg p)
    simp [hp0]

lemma u_site_eq_sum_binEnt (μ : FinDist (Word n)) (i : Fin n) :
    u_site μ i = ∑ p₁ : Word n, ∑ p₂ : Word n,
      (pastDist μ i).p p₁ * (pastDist μ i).p p₂ *
        binEnt (omitForecast μ i p₁ * omitForecast μ i p₂) := by
  have h1 : u_site μ i =
      (μ.prod μ).Hcond (fun x => x.1 i || x.2 i)
        (fun x => (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2)) := by
    unfold u_site
    rw [← resampDist_map_ret1 μ, FinDist.Hcond_map]
    rfl
  rw [h1, FinDist.Hcond_eq_sum_condDist, Fintype.sum_prod_type]
  have hmarg : ∀ p₁ p₂ : Word n,
      ((μ.prod μ).map (fun x => (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2))).p (p₁, p₂) =
        (pastDist μ i).p p₁ * (pastDist μ i).p p₂ := by
    intro p₁ p₂
    simp only [FinDist.map, FinDist.prod, pastDist, Fintype.sum_prod_type]
    have hfac : ∀ a b : Word n,
        (if (FinDist.prefMask i.val a, FinDist.prefMask i.val b) = (p₁, p₂) then μ.p a * μ.p b else 0) =
        (if FinDist.prefMask i.val a = p₁ then μ.p a else 0) *
        (if FinDist.prefMask i.val b = p₂ then μ.p b else 0) := by
      intro a b
      by_cases h1 : FinDist.prefMask i.val a = p₁ <;> by_cases h2 : FinDist.prefMask i.val b = p₂ <;>
        simp [h1, h2]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  have hjoint0 : ∀ p₁ p₂ : Word n,
      ((μ.prod μ).map (fun x => (x.1 i || x.2 i,
        (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2)))).p (false, (p₁, p₂)) =
      (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p₁) *
      (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p₂) := by
    intro p₁ p₂
    simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
    have hfac : ∀ a b : Word n,
        (if (a i || b i, (FinDist.prefMask i.val a, FinDist.prefMask i.val b)) = (false, (p₁, p₂))
          then μ.p a * μ.p b else 0) =
        (if (a i, FinDist.prefMask i.val a) = (false, p₁) then μ.p a else 0) *
        (if (b i, FinDist.prefMask i.val b) = (false, p₂) then μ.p b else 0) := by
      intro a b
      by_cases h1 : a i = false ∧ FinDist.prefMask i.val a = p₁ <;>
      by_cases h2 : b i = false ∧ FinDist.prefMask i.val b = p₂
      · simp [h1.1, h1.2, h2.1, h2.2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
        have hnot : ¬((a i = false ∧ b i = false) ∧ FinDist.prefMask i.val a = p₁ ∧ FinDist.prefMask i.val b = p₂) :=
          fun h => h2 ⟨h.1.2, h.2.2⟩
        simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
        have hnot : ¬((a i = false ∧ b i = false) ∧ FinDist.prefMask i.val a = p₁ ∧ FinDist.prefMask i.val b = p₂) :=
          fun h => h1 ⟨h.1.1, h.2.1⟩
        simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
        have hnot : ¬((a i = false ∧ b i = false) ∧ FinDist.prefMask i.val a = p₁ ∧ FinDist.prefMask i.val b = p₂) :=
          fun h => h1 ⟨h.1.1, h.2.1⟩
        simp [h1, h2, hnot]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  by_cases hpos : 0 < ((μ.prod μ).map (fun x =>
      (FinDist.prefMask i.val x.1, FinDist.prefMask i.val x.2))).p (p₁, p₂)
  · simp only [hpos, ↓reduceDIte]
    rw [FinDist.ent_bool]
    have hmul_pos : 0 < (pastDist μ i).p p₁ * (pastDist μ i).p p₂ := by rwa [← hmarg p₁ p₂]
    have hp1 : 0 < (pastDist μ i).p p₁ := by
      by_contra hle
      have h0 : (pastDist μ i).p p₁ = 0 := le_antisymm (le_of_not_gt hle) ((pastDist μ i).nonneg p₁)
      rw [h0, zero_mul] at hmul_pos; exact lt_irrefl 0 hmul_pos
    have hp2 : 0 < (pastDist μ i).p p₂ := by
      by_contra hle
      have h0 : (pastDist μ i).p p₂ = 0 := le_antisymm (le_of_not_gt hle) ((pastDist μ i).nonneg p₂)
      rw [h0, mul_zero] at hmul_pos; exact lt_irrefl 0 hmul_pos
    refine congrArg₂ (· * ·) (hmarg p₁ p₂) (congrArg binEnt ?_)
    simp only [FinDist.condDist, hjoint0 p₁ p₂, hmarg p₁ p₂, omitForecast, hp1, hp2, ↓reduceDIte]
    rw [mul_div_mul_comm]
    rfl
  · simp only [hpos, ↓reduceDIte]
    have h0 : (pastDist μ i).p p₁ * (pastDist μ i).p p₂ = 0 := by
      rw [← hmarg p₁ p₂]
      exact le_antisymm (le_of_not_gt hpos) ((FinDist.map _ _).nonneg _)
    rw [h0, zero_mul]

lemma v_site_le_u_site (μ : FinDist (Word n)) (i : Fin n) :
    v_site μ i ≤ u_site μ i := by
  unfold v_site u_site
  let φ : (Fin n → Fin 4 × Fin 4) → Word n × Word n :=
    fun f => ((extractPasts i f).1, (extractPasts i f).2.1)
  have hcomp : pastRet1 i = fun ω => φ (pastQuad i ω) := funext fun ω => pastRet1_from_pastQuad i ω
  rw [hcomp]
  exact FinDist.Hcond_le_Hcond_comp (resampDist μ) _ (pastQuad i) φ

end FranklUnionClosedEntropy
