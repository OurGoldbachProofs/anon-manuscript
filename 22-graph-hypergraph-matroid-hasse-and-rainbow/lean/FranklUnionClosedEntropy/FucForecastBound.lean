/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

variable {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)

lemma u_site_ge_label_binEnt :
    ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
      binEnt (G.nodes k₁ * G.nodes k₂) ≤ u_site μ i := by
  have hu1 : u_site μ i =
      (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i) (fun x => pastRet1 i x.1) := by
    unfold u_site
    rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
  rw [hu1]
  have hcond_le :
      (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i)
        (fun x => (pastRet1 i x.1, (x.2.1, x.2.2.1))) ≤
      (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i) (fun x => pastRet1 i x.1) :=
    FinDist.Hcond_le_Hcond_comp _ _ _ Prod.fst
  refine le_trans ?_ hcond_le

  have hpush : (liftedDist G μ i).Hcond (fun x => x.1.1 i || x.1.2.1 i)
      (fun x => (pastRet1 i x.1, (x.2.1, x.2.2.1))) =
      ((armLabelDist G μ i).prod (armLabelDist G μ i)).Hcond
        (fun y => y.1.1 || y.2.1) (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))) := by
    rw [← liftedDist_map_ret1 G μ i, FinDist.Hcond_map]; rfl
  rw [hpush, FinDist.Hcond_eq_sum_condDist, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hmarg : ∀ u₁ u₂ : Word n, ∀ k₁ k₂ : Fin K,
      (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
        (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂)) =
      ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := by
    intro u₁ u₂ k₁ k₂
    change ∑ y : (Bool × Word n × Fin K) × (Bool × Word n × Fin K),
        (if ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)) = ((u₁, u₂), (k₁, k₂)) then
          ((armLabelDist G μ i).prod (armLabelDist G μ i)).p y else 0) = _
    simp only [FinDist.prod, armLabelDist, Fintype.sum_prod_type]
    have hsep : ∀ b₁ u₁' k₁' b₂ u₂' k₂',
        (if ((u₁', u₂'), (k₁', k₂')) = ((u₁, u₂), (k₁, k₂)) then
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁') *
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂')
        else 0) =
        (if (u₁', k₁') = (u₁, k₁) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁' else 0) *
        (if (u₂', k₂') = (u₂, k₂) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂' else 0) := by
      intro b₁ u₁' k₁' b₂ u₂' k₂'
      by_cases h1 : (u₁', k₁') = (u₁, k₁) <;> by_cases h2 : (u₂', k₂') = (u₂, k₂)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp
      · simp only [Prod.mk.injEq] at h1 h2 ⊢; simp [h1, h2]
      · simp only [Prod.mk.injEq] at h1 h2 ⊢; simp [h1, h2]
      · simp only [Prod.mk.injEq] at h1 h2 ⊢; simp [h1, h2]; tauto
    simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∀ u k, ∑ b : Bool, ∑ u' : Word n, ∑ k' : Fin K,
        (if (u', k') = (u, k) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
        (pastDist μ i).p u * pastBary G μ i u k := by
      intro u k
      have hs : ∀ b : Bool, ∀ u' : Word n,
          (∑ k' : Fin K, if (u', k') = (u, k) then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
          if u' = u then (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u) * labelKer G μ i u b k
          else 0 := by
        intro b u'
        by_cases hu : u' = u
        · subst hu; simp
        · simp [hu]
      simp_rw [hs]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bayes_joint_eq, Fintype.sum_bool]
      simp; ring
    rw [h1 u₁ k₁, h1 u₂ k₂]
  have hjoint0 : ∀ u₁ u₂ : Word n, ∀ k₁ k₂ : Fin K,
      (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
        (fun y => (y.1.1 || y.2.1, ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))))).p (false, ((u₁, u₂), (k₁, k₂))) =
      ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) *
        (G.nodes k₁ * G.nodes k₂) := by
    intro u₁ u₂ k₁ k₂
    change ∑ y : (Bool × Word n × Fin K) × (Bool × Word n × Fin K),
        (if (y.1.1 || y.2.1, ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))) = (false, ((u₁, u₂), (k₁, k₂))) then
          ((armLabelDist G μ i).prod (armLabelDist G μ i)).p y else 0) = _
    simp only [FinDist.prod, armLabelDist, Fintype.sum_prod_type]
    have hsep : ∀ b₁ u₁' k₁' b₂ u₂' k₂',
        (if (b₁ || b₂, ((u₁', u₂'), (k₁', k₂'))) = (false, ((u₁, u₂), (k₁, k₂))) then
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁') *
          ((μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂')
        else 0) =
        (if (b₁, (u₁', k₁')) = (false, (u₁, k₁)) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₁, u₁') * labelKer G μ i u₁' b₁ k₁' else 0) *
        (if (b₂, (u₂', k₂')) = (false, (u₂, k₂)) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b₂, u₂') * labelKer G μ i u₂' b₂ k₂' else 0) := by
      intro b₁ u₁' k₁' b₂ u₂' k₂'
      by_cases h1 : b₁ = false ∧ u₁' = u₁ ∧ k₁' = k₁ <;>
      by_cases h2 : b₂ = false ∧ u₂' = u₂ ∧ k₂' = k₂
      · rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, rfl, rfl⟩; simp
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]; simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]; simp [h1, h2]
      · simp only [Prod.mk.injEq, Bool.or_eq_false_iff]; simp [h1, h2]; tauto
    simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∀ u k, ∑ b : Bool, ∑ u' : Word n, ∑ k' : Fin K,
        (if (b, (u', k')) = (false, (u, k)) then
          (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
        (pastDist μ i).p u * pastBary G μ i u k * G.nodes k := by
      intro u k
      have hs : ∀ b : Bool, ∀ u' : Word n,
          (∑ k' : Fin K, if (b, (u', k')) = (false, (u, k)) then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (b, u') * labelKer G μ i u' b k' else 0) =
          if b = false then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (false, u) * labelKer G μ i u false k
          else 0 else 0 := by
        intro b u'
        by_cases hb : b = false <;> by_cases hu : u' = u
        · subst hb; subst hu; simp
        · simp [hb, hu]
        · simp [hb, hu]
        · simp [hb, hu]
      simp_rw [hs]
      have hs2 : ∀ b : Bool,
          (∑ u' : Word n, if b = false then if u' = u then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (false, u) * labelKer G μ i u false k
          else 0 else 0) =
          if b = false then
            (μ.map (fun w => (w i, FinDist.prefMask i.val w))).p (false, u) * labelKer G μ i u false k
          else 0 := by intro b; split_ifs <;> simp
      simp_rw [hs2, Fintype.sum_bool]
      simpa using bayes_joint_eq G μ i u false k
    rw [h1 u₁ k₁, h1 u₂ k₂]; ring
  have hterm : ∀ u₁ u₂ : Word n, ∀ k₁ k₂ : Fin K,
      (if h : 0 < (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
          (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂)) then
        (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
          (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂)) *
        (FinDist.condDist ((armLabelDist G μ i).prod (armLabelDist G μ i))
          (fun y => y.1.1 || y.2.1) (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))
          ((u₁, u₂), (k₁, k₂)) h).ent
      else 0) =
      ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) *
        binEnt (G.nodes k₁ * G.nodes k₂) := by
    intro u₁ u₂ k₁ k₂
    by_cases h : 0 < (((armLabelDist G μ i).prod (armLabelDist G μ i)).map
        (fun y => ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))).p ((u₁, u₂), (k₁, k₂))
    · simp only [h, ↓reduceDIte, FinDist.ent_bool]
      refine congrArg₂ (· * ·) (hmarg u₁ u₂ k₁ k₂) (congrArg binEnt ?_)
      simp only [FinDist.condDist, hjoint0 u₁ u₂ k₁ k₂, hmarg u₁ u₂ k₁ k₂]
      have hpos : 0 < ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := by rwa [← hmarg u₁ u₂ k₁ k₂]
      exact mul_div_cancel_left₀ _ hpos.ne'
    · simp only [h, ↓reduceDIte]
      have h0 : ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) = 0 := by
        rw [← hmarg u₁ u₂ k₁ k₂]
        exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
      rw [h0, zero_mul]
  simp_rw [hterm]
  have hreord :
      (∑ u₁ : Word n, ∑ u₂ : Word n, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
        ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
        ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) * binEnt (G.nodes k₁ * G.nodes k₂)) =
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        binEnt (G.nodes k₁ * G.nodes k₂) := by
    have hswap1 : ∀ u₁ : Word n,
        (∑ u₂ : Word n, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) * binEnt (G.nodes k₁ * G.nodes k₂)) =
        ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * (labelPrior G μ i).p k₂ *
            binEnt (G.nodes k₁ * G.nodes k₂) := by
      intro u₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [labelPrior_p]
      have : ∀ u₂ : Word n,
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) * binEnt (G.nodes k₁ * G.nodes k₂) =
          ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * binEnt (G.nodes k₁ * G.nodes k₂) *
          ((pastDist μ i).p u₂ * pastBary G μ i u₂ k₂) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum]; ring
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have : ∀ u₁ : Word n,
        ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) * (labelPrior G μ i).p k₂ *
          binEnt (G.nodes k₁ * G.nodes k₂) =
        ((pastDist μ i).p u₁ * pastBary G μ i u₁ k₁) *
          ((labelPrior G μ i).p k₂ * binEnt (G.nodes k₁ * G.nodes k₂)) := fun _ => by ring
    simp_rw [this, ← Finset.sum_mul, ← labelPrior_p]; ring
  rw [hreord]

end FranklUnionClosedEntropy
