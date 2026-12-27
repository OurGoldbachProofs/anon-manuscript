/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucLabelCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)

theorem refinement_site_bound
    (tWeight : Fin K → Fin K → Fin 4 → ℝ)
    (ht_pos : ∀ k₁ k₂ s, 0 < tWeight k₁ k₂ s)
    (htable : ∀ k₁ k₂ k₃ k₄ : Fin K, ∀ J : FinDist (Fin 4 × Fin 4),
      (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
      ∑ p : Fin 4 × Fin 4, J.p p * Real.log (tWeight k₁ k₂ p.1 * tWeight k₃ k₄ p.2) ≤
        W_table J - J.ent) :
    ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
      (2 * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
        (1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) +
        binEnt (G.nodes k₁ * G.nodes k₂) -
        (3 / 2 : ℝ) * (G.err k₁ + G.err k₂)) ≤ S_site μ i := by
  let w' : ℝ := (1 / 4 : ℝ) * ∑ m : Fin 4,
    (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
      (fun x => (pastQuad i x.1, x.2))
  let j' : ℝ := (liftedDist G μ i).Hcond (fun x => quadWord x.1 i)
    (fun x => (pastQuad i x.1, x.2))
  have hw_ge : w' ≤ w_site μ i := by
    unfold w' w_site
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
    have hpush : (resampDist μ).Hcond (fun ω => crossBit m (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
        (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
          (fun x => pastQuad i x.1) := by
      rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
    rw [hpush]
    exact FinDist.Hcond_le_Hcond_comp _ _ _ Prod.fst

  have hwj_ge :
      ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) ≤ w' - j' := by
    set cond := fun x : Quad n × (Fin K × Fin K × Fin K × Fin K) => (pastQuad i x.1, x.2)
    have hw'_fib : w' = ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
        ((liftedDist G μ i).map cond).p fk *
          W_table (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk)
      else 0 := by
      unfold w' W_table
      have hm_eq : ∀ m : Fin 4,
          (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond =
          ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
            ((liftedDist G μ i).map cond).p fk *
              (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).H
                (fun p => crossBit m p.1 p.2)
          else 0 := by
        intro m
        rw [FinDist.Hcond_eq_sum_condDist]
        refine Finset.sum_congr rfl fun fk _ => ?_
        split_ifs with hfk
        · congr 1
          unfold FinDist.H
          congr 1
          ext b
          simp only [FinDist.map, FinDist.condDist]
          have hite_div : ∀ p : Fin 4 × Fin 4,
              (if crossBit m p.1 p.2 = b then
                (∑ x, if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0) /
                  ∑ x, if cond x = fk then (liftedDist G μ i).p x else 0
              else 0) =
              (if crossBit m p.1 p.2 = b then
                ∑ x, if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0
              else 0) / ∑ x, if cond x = fk then (liftedDist G μ i).p x else 0 := fun p => by
            split_ifs <;> simp
          simp_rw [hite_div, ← Finset.sum_div]
          congr 1
          have hpush : ∀ p : Fin 4 × Fin 4,
              (if crossBit m p.1 p.2 = b then
                ∑ x, if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0
              else 0) =
              ∑ x, if crossBit m p.1 p.2 = b then
                if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0 else 0 := by
            intro p; split_ifs <;> simp
          simp_rw [hpush]
          rw [Finset.sum_comm]
          symm
          refine Finset.sum_congr rfl fun x _ => ?_
          calc ∑ p : Fin 4 × Fin 4, (if crossBit m p.1 p.2 = b then
                  if (quadWord x.1 i, cond x) = (p, fk) then (liftedDist G μ i).p x else 0 else 0)
              = ∑ p : Fin 4 × Fin 4, if quadWord x.1 i = p then
                  if crossBit m p.1 p.2 = b ∧ cond x = fk then (liftedDist G μ i).p x else 0 else 0 :=
                Finset.sum_congr rfl fun p _ => by
                  by_cases h1 : quadWord x.1 i = p
                  · subst h1; by_cases h2 : crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2 = b <;>
                      by_cases h3 : cond x = fk <;> simp [h2, h3]
                  · simp [h1]
            _ = if (crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2, cond x) = (b, fk) then
                  (liftedDist G μ i).p x else 0 := by simp [Prod.mk.injEq]
        · rfl
      change (1 / 4 : ℝ) * ∑ m : Fin 4,
          (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond = _
      simp_rw [hm_eq]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun fk _ => ?_
      split_ifs with hfk
      · rw [← Finset.mul_sum]; ring
      · simp
    have hj'_fib : j' = ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
        ((liftedDist G μ i).map cond).p fk *
          (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).ent
      else 0 := FinDist.Hcond_eq_sum_condDist _ _ _
    have hL_fib : ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
        ∑ fk, if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
          ((liftedDist G μ i).map cond).p fk *
            ∑ p : Fin 4 × Fin 4,
              (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).p p *
                Real.log (tWeight fk.2.1 fk.2.2.1 p.1 * tWeight fk.2.2.2.1 fk.2.2.2.2 p.2)
        else 0 := by
      have hterm : ∀ fk,
          (if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
            ((liftedDist G μ i).map cond).p fk *
              ∑ p : Fin 4 × Fin 4,
                (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk).p p *
                  Real.log (tWeight fk.2.1 fk.2.2.1 p.1 * tWeight fk.2.2.2.1 fk.2.2.2.2 p.2)
          else 0) =
          ∑ p : Fin 4 × Fin 4,
            ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) *
              Real.log (tWeight fk.2.1 fk.2.2.1 p.1 * tWeight fk.2.2.2.1 fk.2.2.2.2 p.2) := by
        intro fk
        by_cases hfk : 0 < ((liftedDist G μ i).map cond).p fk
        · simp only [hfk, ↓reduceDIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [FinDist.condDist]
          rw [← mul_assoc, mul_div_cancel₀ _ hfk.ne']
        · simp only [hfk, ↓reduceDIte]
          have h0 : ((liftedDist G μ i).map cond).p fk = 0 :=
            le_antisymm (le_of_not_gt hfk) ((FinDist.map _ _).nonneg _)
          symm
          refine Finset.sum_eq_zero fun p _ => ?_
          have hp0 : ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
            have hle : ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) ≤
                ((liftedDist G μ i).map cond).p fk := by
              simp only [FinDist.map]
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Prod.mk.inj h1).2 h2
              · exact (liftedDist G μ i).nonneg x
              · exact le_rfl
            linarith [((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).nonneg (p, fk)]
          rw [hp0, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', FinDist.sum_map_mul]
    rw [hw'_fib, hj'_fib, hL_fib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun fk _ => ?_
    split_ifs with hfk
    · rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left (htable fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2 _ ?_) hfk.le
      intro p hnc
      simp only [FinDist.condDist]
      have hnum0 : ((liftedDist G μ i).map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
        simp only [FinDist.map]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with heq
        · by_contra hne
          have hpos : 0 < (liftedDist G μ i).p x :=
            lt_of_le_of_ne ((liftedDist G μ i).nonneg x) (Ne.symm hne)
          have hr_pos : 0 < (resampDist μ).p x.1 := by
            by_contra hle
            have hr0 : (resampDist μ).p x.1 = 0 := le_antisymm (le_of_not_gt hle) ((resampDist μ).nonneg x.1)
            simp only [liftedDist, hr0, zero_mul] at hpos
            exact lt_irrefl 0 hpos
          have hcompat := congrFun (resampDist_support_compat μ hr_pos) i
          simp only [bitOr] at hcompat
          have hc : isCompat (quadWord x.1 i).1 (quadWord x.1 i).2 = true :=
            (isCompat_pairState _ _ _ _).mpr hcompat
          rw [(Prod.mk.inj heq).1] at hc
          rw [hnc] at hc
          exact Bool.false_ne_true hc
        · rfl
      rw [hnum0, zero_div]
    · simp

  have hlog_eval :
      ∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
      2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s) := by
    have hsplit : ∀ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (liftedDist G μ i).p x *
          Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1 *
                    tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
        (liftedDist G μ i).p x * Real.log (tWeight x.2.1 x.2.2.1 (quadWord x.1 i).1) +
        (liftedDist G μ i).p x * Real.log (tWeight x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) := by
      intro x
      rw [Real.log_mul (ht_pos _ _ _).ne' (ht_pos _ _ _).ne', mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hret_log : ∀ (proj : (Quad n × (Fin K × Fin K × Fin K × Fin K)) →
          (Bool × Word n × Fin K) × (Bool × Word n × Fin K)),
        (liftedDist G μ i).map proj = (armLabelDist G μ i).prod (armLabelDist G μ i) →
        ∑ x, (liftedDist G μ i).p x *
          Real.log (tWeight (proj x).1.2.2 (proj x).2.2.2 (pairState (proj x).1.1 (proj x).2.1)) =
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s) := by
      intro proj hproj
      have h1 := (FinDist.sum_map_mul (liftedDist G μ i) proj
        (fun y => Real.log (tWeight y.1.2.2 y.2.2.2 (pairState y.1.1 y.2.1)))).symm
      rw [h1, hproj]
      simp only [FinDist.prod, armLabelDist, Fintype.sum_prod_type]
      simp_rw [bayes_joint_eq]
      have hswap :
          (∑ b₁ : Bool, ∑ u₁ : Word n, ∑ k₁ : Fin K,
            ∑ b₂ : Bool, ∑ u₂ : Word n, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
          ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
            ∑ b₁ : Bool, ∑ b₂ : Bool,
              ((if b₁ then 1 - G.nodes k₁ else G.nodes k₁) *
               (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by

        have hstep1 : ∀ b₁ u₁ k₁ b₂,
            (∑ u₂ : Word n, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
            ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
          intro b₁ u₁ k₁ b₂
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [labelPrior_p]
          have : ∀ u₂ : Word n,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) =
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              (if b₂ then 1 - G.nodes k₂ else G.nodes k₂) * Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) *
              ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum]; ring
        simp_rw [hstep1]
        have hstep2 : ∀ b₁,
            (∑ u₁ : Word n, ∑ k₁ : Fin K, ∑ b₂ : Bool, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
            ∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ b₂ : Bool,
              ((labelPrior G μ i).p k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
          intro b₁
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          have hswap_b2 : (∑ b₂ : Bool, ∑ u₁ : Word n, ∑ k₂ : Fin K,
              ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
              ∑ k₂ : Fin K, ∑ b₂ : Bool,
              ((labelPrior G μ i).p k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
              ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
              Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
            have h1 : ∀ b₂ : Bool,
                (∑ u₁ : Word n, ∑ k₂ : Fin K,
                  ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
                  ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                  Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) =
                ∑ k₂ : Fin K,
                  ((labelPrior G μ i).p k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
                  ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                  Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) := by
              intro b₂
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k₂ _ => ?_
              have : ∀ u₁ : Word n,
                  ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁ * (if b₁ then 1 - G.nodes k₁ else G.nodes k₁)) *
                  ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                  Real.log (tWeight k₁ k₂ (pairState b₁ b₂)) =
                  ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
                  ((if b₁ then 1 - G.nodes k₁ else G.nodes k₁) *
                   ((labelPrior G μ i).p k₂ * (if b₂ then 1 - G.nodes k₂ else G.nodes k₂)) *
                   Real.log (tWeight k₁ k₂ (pairState b₁ b₂))) := fun _ => by ring
              simp_rw [this, ← Finset.sum_mul, ← labelPrior_p]; ring
            simp_rw [h1]
            exact Finset.sum_comm
          exact hswap_b2
        simp_rw [hstep2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      congr 1
      rw [← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp pairStateEquiv.symm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : pairState (pairStateEquiv.symm s).1 (pairStateEquiv.symm s).2 = s :=
        pairStateEquiv.apply_symm_apply s
      rw [← stateProb_pairState, hs]
    have hr1 := hret_log _ (liftedDist_map_ret1 G μ i)
    have hr2 := hret_log _ (liftedDist_map_ret2 G μ i)
    change (∑ x, (liftedDist G μ i).p x *
        Real.log (tWeight x.2.1 x.2.2.1 (pairState (x.1.1 i) (x.1.2.1 i)))) +
      (∑ x, (liftedDist G μ i).p x *
        Real.log (tWeight x.2.2.2.1 x.2.2.2.2 (pairState (x.1.2.2.1 i) (x.1.2.2.2 i)))) = _
    rw [hr1, hr2]; ring

  have hj_gap := liftedDist_j_gap G μ i
  have hent_gap := labelPrior_ent_gap G μ i
  have hu_ge := u_site_ge_label_binEnt G μ i
  set e' := ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k)
  set errSum := ∑ k : Fin K, (labelPrior G μ i).p k * G.err k
  have hS_step : (w' - j') + e' +
      (∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        binEnt (G.nodes k₁ * G.nodes k₂)) - 3 * errSum ≤ S_site μ i := by
    unfold S_site
    dsimp only [e', errSum] at hent_gap hj_gap ⊢
    linarith
  have hsym_avg : ∀ f : Fin K → ℝ,
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        ((1 / 2 : ℝ) * (f k₁ + f k₂)) =
      ∑ k : Fin K, (labelPrior G μ i).p k * f k := by
    intro f
    have hsplit : ∀ k₁ k₂ : Fin K,
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ * ((1 / 2 : ℝ) * (f k₁ + f k₂)) =
        (1 / 2 : ℝ) * ((labelPrior G μ i).p k₁ * f k₁ * (labelPrior G μ i).p k₂) +
        (1 / 2 : ℝ) * ((labelPrior G μ i).p k₁ * ((labelPrior G μ i).p k₂ * f k₂)) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ k₁ : Fin K, (labelPrior G μ i).p k₁ * f k₁ * ∑ k₂ : Fin K, (labelPrior G μ i).p k₂ =
        ∑ k : Fin K, (labelPrior G μ i).p k * f k := by
      simp_rw [(labelPrior G μ i).sum_eq_one, mul_one]
    have h2 : ∑ k₁ : Fin K, (labelPrior G μ i).p k₁ * ∑ k₂ : Fin K, (labelPrior G μ i).p k₂ * f k₂ =
        ∑ k : Fin K, (labelPrior G μ i).p k * f k := by
      rw [← Finset.sum_mul, (labelPrior G μ i).sum_eq_one, one_mul]
    rw [h1, h2]; ring
  have hLHS_eq :
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        (2 * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
          (1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) +
          binEnt (G.nodes k₁ * G.nodes k₂) -
          (3 / 2 : ℝ) * (G.err k₁ + G.err k₂)) =
      (2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
      e' +
      (∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        binEnt (G.nodes k₁ * G.nodes k₂)) -
      3 * errSum := by
    have hrew : ∀ k₁ k₂ : Fin K,
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          (2 * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
            (1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) +
            binEnt (G.nodes k₁ * G.nodes k₂) -
            (3 / 2 : ℝ) * (G.err k₁ + G.err k₂)) =
        2 * ((labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (tWeight k₁ k₂ s)) +
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ((1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂))) +
        (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ * binEnt (G.nodes k₁ * G.nodes k₂) -
        3 * ((labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ((1 / 2 : ℝ) * (G.err k₁ + G.err k₂))) := fun _ _ => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsym_avg (fun k => binEnt (G.nodes k)), hsym_avg G.err]
  rw [hLHS_eq]
  linarith

end FranklUnionClosedEntropy
