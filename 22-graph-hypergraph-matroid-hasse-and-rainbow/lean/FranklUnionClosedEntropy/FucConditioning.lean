/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucEntropy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

namespace FinDist
variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
lemma H_pair_le [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) :
    H μ (fun ω => (f ω, g ω)) ≤ H μ f + H μ g := by
  set p := (μ.map (fun ω => (f ω, g ω))).p
  set px := (μ.map f).p
  set qy := (μ.map g).p
  have hmarg1 : ∀ a : α, ∑ b : β, p (a, b) = px a := by
    intro a
    simp only [p, px, map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc ∑ b : β, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
        = ∑ b : β, if g ω = b then (if f ω = a then μ.p ω else 0) else 0 :=
          Finset.sum_congr rfl fun b _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
      _ = if f ω = a then μ.p ω else 0 := by simp
  have hmarg2 : ∀ b : β, ∑ a : α, p (a, b) = qy b := by
    intro b
    simp only [p, qy, map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc ∑ a : α, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
        = ∑ a : α, if f ω = a then (if g ω = b then μ.p ω else 0) else 0 :=
          Finset.sum_congr rfl fun a _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
      _ = if g ω = b then μ.p ω else 0 := by simp
  have hterm : ∀ x : α × β,
      (if p x = 0 then 0 else p x * Real.log (px x.1 * qy x.2 / p x)) ≤
      px x.1 * qy x.2 - p x := by
    intro x
    by_cases hp : p x = 0
    · simp only [hp, ↓reduceIte, sub_zero]
      exact mul_nonneg ((μ.map f).nonneg x.1) ((μ.map g).nonneg x.2)
    · simp only [hp, ↓reduceIte]
      have hp_pos : 0 < p x := lt_of_le_of_ne ((μ.map _).nonneg x) (Ne.symm hp)
      have hpx_pos : 0 < px x.1 := by
        have hle : p x ≤ px x.1 := by
          rw [← hmarg1 x.1]
          exact Finset.single_le_sum (fun b _ => (μ.map _).nonneg (x.1, b)) (Finset.mem_univ x.2)
        linarith
      have hqy_pos : 0 < qy x.2 := by
        have hle : p x ≤ qy x.2 := by
          rw [← hmarg2 x.2]
          exact Finset.single_le_sum (fun a _ => (μ.map _).nonneg (a, x.2)) (Finset.mem_univ x.1)
        linarith
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < px x.1 * qy x.2 / p x)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hR : p x * (px x.1 * qy x.2 / p x - 1) = px x.1 * qy x.2 - p x := by
        field_simp [hp_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
  have hRHS : ∑ x : α × β, (px x.1 * qy x.2 - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type]
    have h1 : ∑ x : α, ∑ y : β, px x * qy y = 1 := by
      simp_rw [← Finset.mul_sum]
      change ∑ x : α, px x * (∑ y : β, (μ.map g).p y) = 1
      rw [(μ.map g).sum_eq_one]
      simp only [mul_one]
      exact (μ.map f).sum_eq_one
    have h2 : ∑ x : α × β, p x = 1 := (μ.map (fun ω => (f ω, g ω))).sum_eq_one
    linarith
  have hLHS : ∑ x : α × β, (if p x = 0 then 0 else p x * Real.log (px x.1 * qy x.2 / p x)) =
      H μ (fun ω => (f ω, g ω)) - H μ f - H μ g := by
    have hsplit : ∀ x : α × β,
        (if p x = 0 then 0 else p x * Real.log (px x.1 * qy x.2 / p x)) =
        Real.negMulLog (p x) + p x * Real.log (px x.1) + p x * Real.log (qy x.2) := by
      intro x
      by_cases hp : p x = 0
      · simp only [hp, ↓reduceIte, Real.negMulLog_zero, zero_mul, add_zero]
      · simp only [hp, ↓reduceIte]
        have hp_pos : 0 < p x := lt_of_le_of_ne ((μ.map _).nonneg x) (Ne.symm hp)
        have hpx_pos : 0 < px x.1 := by
          have hle : p x ≤ px x.1 := by
            rw [← hmarg1 x.1]
            exact Finset.single_le_sum (fun b _ => (μ.map _).nonneg (x.1, b)) (Finset.mem_univ x.2)
          linarith
        have hqy_pos : 0 < qy x.2 := by
          have hle : p x ≤ qy x.2 := by
            rw [← hmarg2 x.2]
            exact Finset.single_le_sum (fun a _ => (μ.map _).nonneg (a, x.2)) (Finset.mem_univ x.1)
          linarith
        rw [Real.log_div (mul_pos hpx_pos hqy_pos).ne' hp_pos.ne',
            Real.log_mul hpx_pos.ne' hqy_pos.ne', Real.negMulLog]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ x : α × β, p x * Real.log (px x.1) = -H μ f := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, hmarg1]
      simp only [H, ent, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rfl
    have h2 : ∑ x : α × β, p x * Real.log (qy x.2) = -H μ g := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hmarg2]
      simp only [H, ent, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rfl
    rw [h1, h2]
    change H μ (fun ω => (f ω, g ω)) + -H μ f + -H μ g = _
    ring
  linarith

lemma Hcond_le_H [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) : Hcond μ f g ≤ H μ f := by
  unfold Hcond; linarith [H_pair_le μ f g]

lemma H_pair_of_comp [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (g : Ω → α) (φ : α → β) : H μ (fun ω => (g ω, φ (g ω))) = H μ g := by
  have h1 : H μ (fun ω => (g ω, φ (g ω))) = H (μ.map g) (fun a => (a, φ a)) :=
    (H_comp_eq μ g (fun a => (a, φ a))).symm
  rw [h1, H]
  exact ent_map_of_injective (μ.map g) fun x y h => (Prod.mk.inj h).1

lemma H_comp_le [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (g : Ω → α) (φ : α → β) : H μ (φ ∘ g) ≤ H μ g := by
  have h1 : H μ g = H μ (fun ω => (g ω, φ (g ω))) := (H_pair_of_comp μ g φ).symm
  have h2 : H μ (fun ω => (g ω, φ (g ω))) = H μ (φ ∘ g) + Hcond μ g (φ ∘ g) :=
    H_pair_eq μ g (φ ∘ g)
  linarith [Hcond_nonneg μ g (φ ∘ g)]

lemma Hcond_comp_eq_zero [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (g : Ω → α) (φ : α → β) : Hcond μ (fun ω => φ (g ω)) g = 0 := by
  unfold Hcond
  rw [H_swap, H_pair_of_comp, sub_self]

lemma Hcond_le_Hcond_comp [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → γ) :
    Hcond μ f g ≤ Hcond μ f (fun ω => φ (g ω)) := by
  have hstep : Hcond μ f (fun ω => (g ω, φ (g ω))) = Hcond μ f g := by
    unfold Hcond
    rw [H_pair_of_comp]
    have heq : H μ (fun ω => (f ω, (g ω, φ (g ω)))) = H μ (fun ω => (f ω, g ω)) := by
      change H μ ((fun p : α × β => (p.1, (p.2, φ p.2))) ∘ (fun ω => (f ω, g ω))) = _
      rw [← H_comp_eq, H, H]
      exact ent_map_of_injective _ fun x y h => by
        cases x; cases y; simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1]
    rw [heq]
  rw [← hstep]
  have hfib : Hcond μ f (fun ω => (g ω, φ (g ω))) =
      ∑ c : γ, if hc : 0 < (μ.map (fun ω => φ (g ω))).p c then
        (μ.map (fun ω => φ (g ω))).p c *
          Hcond (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc) Prod.fst Prod.snd
      else 0 := by
    have hL : Hcond μ f (fun ω => (g ω, φ (g ω))) =
        Hcond μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) - Hcond μ g (fun ω => φ (g ω)) := by
      unfold Hcond
      have h1 : H μ (fun ω => (f ω, (g ω, φ (g ω)))) =
          H μ (fun ω => ((f ω, g ω), φ (g ω))) :=
        H_eq_of_equiv μ (fun ω => ((f ω, g ω), φ (g ω))) (Equiv.prodAssoc α β γ)
      rw [h1]; ring
    rw [hL, Hcond_eq_sum_condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)),
        Hcond_eq_sum_condDist μ g (fun ω => φ (g ω)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [← mul_sub]
      congr 1
      unfold Hcond H
      rw [show ((condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc).map (fun x => (x.1, x.2))) =
          condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc from map_id _]
      congr 1
      have hsnd : (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc).map Prod.snd =
          condDist μ g (fun ω => φ (g ω)) c hc := by
        ext b
        simp only [map, condDist]
        rw [Fintype.sum_prod_type]
        calc ∑ a : α, ∑ b' : β, (if b' = b then
                (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b'), c) / (μ.map (fun ω => φ (g ω))).p c
              else 0)
            = ∑ a : α, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c) /
                (μ.map (fun ω => φ (g ω))).p c :=
              Finset.sum_congr rfl fun a _ => by simp
          _ = (∑ a : α, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c)) /
                (μ.map (fun ω => φ (g ω))).p c := (Finset.sum_div _ _ _).symm
          _ = (μ.map (fun ω => (g ω, φ (g ω)))).p (b, c) / (μ.map (fun ω => φ (g ω))).p c := by
              congr 1
              simp only [FinDist.map]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              calc ∑ a : α, (if ((f ω, g ω), φ (g ω)) = ((a, b), c) then μ.p ω else 0)
                  = ∑ a : α, if f ω = a then (if (g ω, φ (g ω)) = (b, c) then μ.p ω else 0) else 0 :=
                    Finset.sum_congr rfl fun a _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
                _ = if (g ω, φ (g ω)) = (b, c) then μ.p ω else 0 := by simp
      rw [hsnd]
    · simp
  rw [hfib, Hcond_eq_sum_condDist μ f (fun ω => φ (g ω))]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with hc
  · refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hfst : (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc).map Prod.fst =
        condDist μ f (fun ω => φ (g ω)) c hc := by
      ext a
      simp only [map, condDist]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ b : β, ∑ a' : α, (if a' = a then
              (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a', b), c) / (μ.map (fun ω => φ (g ω))).p c
            else 0)
          = ∑ b : β, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c) /
              (μ.map (fun ω => φ (g ω))).p c :=
            Finset.sum_congr rfl fun b _ => by simp
        _ = (∑ b : β, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c)) /
              (μ.map (fun ω => φ (g ω))).p c := (Finset.sum_div _ _ _).symm
        _ = (μ.map (fun ω => (f ω, φ (g ω)))).p (a, c) / (μ.map (fun ω => φ (g ω))).p c := by
            congr 1
            simp only [FinDist.map]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω _ => ?_
            calc ∑ b : β, (if ((f ω, g ω), φ (g ω)) = ((a, b), c) then μ.p ω else 0)
                = ∑ b : β, if g ω = b then (if (f ω, φ (g ω)) = (a, c) then μ.p ω else 0) else 0 :=
                  Finset.sum_congr rfl fun b _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
              _ = if (f ω, φ (g ω)) = (a, c) then μ.p ω else 0 := by simp
    calc Hcond (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc) Prod.fst Prod.snd
        ≤ H (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc) Prod.fst := Hcond_le_H _ _ _
      _ = (condDist μ f (fun ω => φ (g ω)) c hc).ent := by unfold H; rw [hfst]
  · exact le_rfl

lemma Hcond_pair_le [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f₁ : Ω → α) (f₂ : Ω → β) (g : Ω → γ) :
    Hcond μ (fun ω => (f₁ ω, f₂ ω)) g ≤ Hcond μ f₁ g + Hcond μ f₂ g := by
  have hchain : Hcond μ (fun ω => (f₁ ω, f₂ ω)) g =
      Hcond μ f₁ g + Hcond μ f₂ (fun ω => (f₁ ω, g ω)) := by
    unfold Hcond
    have h1 : H μ (fun ω => ((f₁ ω, f₂ ω), g ω)) = H μ (fun ω => (f₂ ω, (f₁ ω, g ω))) := by
      let e : (α × β) × γ ≃ β × (α × γ) :=
        { toFun := fun p => (p.1.2, (p.1.1, p.2))
          invFun := fun q => ((q.2.1, q.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      exact (H_eq_of_equiv μ (fun ω => ((f₁ ω, f₂ ω), g ω)) e).symm
    rw [h1]; ring
  rw [hchain]
  have hdrop : Hcond μ f₂ (fun ω => (f₁ ω, g ω)) ≤ Hcond μ f₂ g :=
    Hcond_le_Hcond_comp μ f₂ (fun ω => (f₁ ω, g ω)) Prod.snd
  linarith

lemma Hcond_split_comp [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f : Ω → α) (φ : α → β) (g : Ω → γ) :
    Hcond μ f g = Hcond μ (fun ω => φ (f ω)) g + Hcond μ f (fun ω => (φ (f ω), g ω)) := by
  unfold Hcond
  have h1 : H μ (fun ω => (f ω, (φ (f ω), g ω))) = H μ (fun ω => (f ω, g ω)) := by
    change H μ ((fun p : α × γ => (p.1, (φ p.1, p.2))) ∘ (fun ω => (f ω, g ω))) = _
    rw [← H_comp_eq, H, H]
    exact ent_map_of_injective _ fun x y h => by
      cases x; cases y; simp only [Prod.mk.injEq] at h; simp [h.1, h.2.2]
  rw [h1]; ring

lemma Hcond_comp_right_equiv [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) (e : β ≃ γ) :
    Hcond μ f (fun ω => e (g ω)) = Hcond μ f g := by
  unfold Hcond
  rw [H_eq_of_equiv μ g e]
  exact congrArg (· - H μ g)
    (H_eq_of_equiv μ (fun ω => (f ω, g ω)) (Equiv.prodCongr (Equiv.refl α) e))

lemma Hcond_map [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (h : Ω → γ) (f : γ → α) (g : γ → β) :
    Hcond (μ.map h) f g = Hcond μ (f ∘ h) (g ∘ h) := by
  unfold Hcond
  rw [H_comp_eq, H_comp_eq]
  rfl

end FinDist

end FranklUnionClosedEntropy
