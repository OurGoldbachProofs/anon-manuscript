/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import FranklUnionClosedEntropy.FucLogBounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

structure FinDist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

namespace FinDist

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

@[ext]
lemma ext {μ ν : FinDist Ω} (h : ∀ ω, μ.p ω = ν.p ω) : μ = ν := by
  cases μ; cases ν; simp only [mk.injEq]; exact funext h

lemma le_one (μ : FinDist Ω) (ω : Ω) : μ.p ω ≤ 1 := by
  rw [← μ.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => μ.nonneg x) (Finset.mem_univ ω)

noncomputable def ent (μ : FinDist Ω) : ℝ :=
  ∑ ω, Real.negMulLog (μ.p ω)

lemma ent_nonneg (μ : FinDist Ω) : 0 ≤ μ.ent :=
  Finset.sum_nonneg fun ω _ => Real.negMulLog_nonneg (μ.nonneg ω) (μ.le_one ω)

noncomputable def map [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) : FinDist α where
  p a := ∑ ω, if f ω = a then μ.p ω else 0
  nonneg a := Finset.sum_nonneg fun ω _ => by split_ifs; exact μ.nonneg ω; exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, μ.sum_eq_one]

lemma map_p_eq_sum_filter [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) (a : α) :
    (μ.map f).p a = ∑ ω ∈ Finset.univ.filter (fun ω => f ω = a), μ.p ω := by
  simp [map, Finset.sum_filter]

lemma map_id [DecidableEq Ω] (μ : FinDist Ω) : μ.map id = μ := by
  ext ω; simp [map]

lemma map_comp [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : α → β) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext b
  simp only [map, Function.comp_apply]
  have h1 : ∀ a : α, (if g a = b then ∑ ω : Ω, if f ω = a then μ.p ω else 0 else 0) =
      ∑ ω : Ω, if g a = b then (if f ω = a then μ.p ω else 0) else 0 := fun a => by
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  calc ∑ a : α, (if g a = b then if f ω = a then μ.p ω else 0 else 0)
      = ∑ a : α, if f ω = a then (if g a = b then μ.p ω else 0) else 0 :=
        Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
    _ = if g (f ω) = b then μ.p ω else 0 := by simp

lemma map_eq_of_support [DecidableEq α] (μ : FinDist Ω) {f g : Ω → α}
    (h : ∀ ω, μ.p ω > 0 → f ω = g ω) : μ.map f = μ.map g := by
  ext a
  simp only [map]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : μ.p ω = 0
  · simp [hp]
  · have hpos : μ.p ω > 0 := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
    rw [h ω hpos]

lemma sum_map_mul [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) (g : α → ℝ) :
    ∑ a, (μ.map f).p a * g a = ∑ ω, μ.p ω * g (f ω) := by
  simp only [map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  calc ∑ a : α, (if f ω = a then μ.p ω else 0) * g a
      = ∑ a : α, if f ω = a then μ.p ω * g a else 0 :=
        Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    _ = μ.p ω * g (f ω) := by simp

lemma ent_map_of_injective [DecidableEq α] (μ : FinDist Ω) {f : Ω → α}
    (hf : Function.Injective f) : (μ.map f).ent = μ.ent := by
  unfold ent
  have hterm : ∀ a : α, (μ.map f).p a =
      ∑ ω : Ω, if f ω = a then μ.p ω else 0 := fun _ => rfl
  classical
  have h1 : ∑ a : α, Real.negMulLog ((μ.map f).p a) =
      ∑ a ∈ Finset.univ.image f, Real.negMulLog ((μ.map f).p a) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    have hzero : (μ.map f).p a = 0 := by
      simp only [map]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h
      · exfalso; exact ha (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, h⟩)
      · rfl
    simp [hzero]
  rw [h1, Finset.sum_image (fun x _ y _ h => hf h)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hp : (μ.map f).p (f ω) = μ.p ω := by
    simp only [map]
    calc ∑ ω' : Ω, (if f ω' = f ω then μ.p ω' else 0)
        = ∑ ω' : Ω, (if ω' = ω then μ.p ω' else 0) :=
          Finset.sum_congr rfl fun ω' _ => by simp [hf.eq_iff]
      _ = μ.p ω := by simp
  rw [hp]

lemma ent_map_of_equiv [DecidableEq α] (μ : FinDist Ω) (e : Ω ≃ α) :
    (μ.map e).ent = μ.ent :=
  ent_map_of_injective μ e.injective

noncomputable def prod (μ : FinDist Ω) (ν : FinDist α) : FinDist (Ω × α) where
  p x := μ.p x.1 * ν.p x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

lemma map_fst_prod [DecidableEq Ω] (μ : FinDist Ω) (ν : FinDist α) :
    (μ.prod ν).map Prod.fst = μ := by
  ext ω
  simp only [map, prod, Fintype.sum_prod_type]
  calc ∑ x : Ω, ∑ y : α, (if x = ω then μ.p x * ν.p y else 0)
      = ∑ x : Ω, if x = ω then μ.p x * ∑ y : α, ν.p y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
        · simp
    _ = μ.p ω * ∑ y : α, ν.p y := by simp
    _ = μ.p ω := by rw [ν.sum_eq_one, mul_one]

lemma map_snd_prod [DecidableEq α] (μ : FinDist Ω) (ν : FinDist α) :
    (μ.prod ν).map Prod.snd = ν := by
  ext a
  simp only [map, prod, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc ∑ y : α, ∑ x : Ω, (if y = a then μ.p x * ν.p y else 0)
      = ∑ y : α, if y = a then (∑ x : Ω, μ.p x) * ν.p y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rw [Finset.sum_mul]
        · simp
    _ = (∑ x : Ω, μ.p x) * ν.p a := by simp
    _ = ν.p a := by rw [μ.sum_eq_one, one_mul]

lemma ent_prod (μ : FinDist Ω) (ν : FinDist α) : (μ.prod ν).ent = μ.ent + ν.ent := by
  simp only [ent, prod, Fintype.sum_prod_type, Real.negMulLog_mul]
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ x : Ω, ∑ y : α, μ.p x * Real.negMulLog (ν.p y) = ∑ y : α, Real.negMulLog (ν.p y) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, μ.sum_eq_one, one_mul]
  have h2 : ∑ x : Ω, ∑ y : α, ν.p y * Real.negMulLog (μ.p x) = ∑ x : Ω, Real.negMulLog (μ.p x) := by
    simp_rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  rw [h1, h2, add_comm]

lemma ent_le_log_card (μ : FinDist Ω) (S : Finset Ω) (hS : S.Nonempty)
    (hsupp : ∀ ω, ω ∉ S → μ.p ω = 0) : μ.ent ≤ Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsumS : ∑ ω ∈ S, μ.p ω = 1 := by
    rw [← μ.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ S) fun ω _ hnot => hsupp ω hnot
  have hentS : μ.ent = ∑ ω ∈ S, Real.negMulLog (μ.p ω) := by
    unfold ent
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun ω _ hnot => by simp [hsupp ω hnot]
  rw [hentS]
  have hterm : ∀ ω ∈ S, Real.negMulLog (μ.p ω) - μ.p ω * Real.log (S.card : ℝ) ≤
      (1 : ℝ) / (S.card : ℝ) - μ.p ω := by
    intro ω _
    by_cases hp : μ.p ω = 0
    · simp only [hp, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hp_pos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
      have harg : 0 < 1 / ((S.card : ℝ) * μ.p ω) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hL : μ.p ω * Real.log (1 / ((S.card : ℝ) * μ.p ω)) =
          Real.negMulLog (μ.p ω) - μ.p ω * Real.log (S.card : ℝ) := by
        rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' hp_pos.ne', Real.negMulLog]
        ring
      have hR : μ.p ω * (1 / ((S.card : ℝ) * μ.p ω) - 1) = (1 : ℝ) / (S.card : ℝ) - μ.p ω := by
        field_simp [hcard_pos.ne', hp_pos.ne']
      linarith
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumS, one_mul] at htot
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumS] at htot
  have h1 : (S.card : ℝ) * ((1 : ℝ) / (S.card : ℝ)) = 1 := mul_one_div_cancel hcard_pos.ne'
  linarith

lemma ent_bool (μ : FinDist Bool) : μ.ent = binEnt (μ.p false) := by
  have hsum : μ.p false + μ.p true = 1 := by
    have := μ.sum_eq_one
    simp only [Fintype.sum_bool, add_comm] at this
    exact this
  have htrue : μ.p true = 1 - μ.p false := by linarith
  simp only [ent, Fintype.sum_bool, htrue, binEnt, add_comm]

noncomputable def H [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) : ℝ :=
  (μ.map f).ent

noncomputable def Hcond [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) : ℝ :=
  H μ (fun ω => (f ω, g ω)) - H μ g

lemma H_comp_eq [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : α → β) :
    H (μ.map f) g = H μ (g ∘ f) := by
  simp only [H, map_comp]

lemma H_eq_of_equiv [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (e : α ≃ β) :
    H μ (fun ω => e (f ω)) = H μ f := by
  change H μ (e ∘ f) = H μ f
  rw [← H_comp_eq, H, H, ent_map_of_equiv]

lemma H_const [DecidableEq α] (μ : FinDist Ω) (c : α) : H μ (fun _ => c) = 0 := by
  have h : (μ.map (fun _ => c)).p = fun a => if c = a then 1 else 0 := by
    funext a
    simp only [map]
    split_ifs with hca
    · simp [μ.sum_eq_one]
    · simp
  unfold H ent
  simp only [h]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs <;> simp

lemma H_pair_eq [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) :
    H μ (fun ω => (f ω, g ω)) = H μ g + Hcond μ f g := by
  unfold Hcond; ring

lemma H_swap [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) :
    H μ (fun ω => (f ω, g ω)) = H μ (fun ω => (g ω, f ω)) :=
  (H_eq_of_equiv μ (fun ω => (f ω, g ω)) (Equiv.prodComm α β)).symm

noncomputable def condDist [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) (b : β) (hb : 0 < (μ.map g).p b) : FinDist α where
  p a := (μ.map (fun ω => (f ω, g ω))).p (a, b) / (μ.map g).p b
  nonneg a := div_nonneg ((μ.map _).nonneg _) hb.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hsum : ∑ a : α, (μ.map (fun ω => (f ω, g ω))).p (a, b) = (μ.map g).p b := by
      simp only [map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      calc ∑ a : α, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
          = ∑ a : α, if f ω = a then (if g ω = b then μ.p ω else 0) else 0 :=
            Finset.sum_congr rfl fun a _ => by
              simp only [Prod.mk.injEq]; split_ifs <;> tauto
        _ = if g ω = b then μ.p ω else 0 := by simp
    rw [hsum, div_self hb.ne']

lemma Hcond_eq_sum_condDist [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) :
    Hcond μ f g = ∑ b : β, if hb : 0 < (μ.map g).p b then
      (μ.map g).p b * (condDist μ f g b hb).ent else 0 := by
  have hmarg : ∀ b : β, ∑ a : α, (μ.map (fun ω => (f ω, g ω))).p (a, b) = (μ.map g).p b := by
    intro b
    simp only [map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc ∑ a : α, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
        = ∑ a : α, if f ω = a then (if g ω = b then μ.p ω else 0) else 0 :=
          Finset.sum_congr rfl fun a _ => by
            simp only [Prod.mk.injEq]; split_ifs <;> tauto
      _ = if g ω = b then μ.p ω else 0 := by simp
  have hpair : H μ (fun ω => (f ω, g ω)) =
      ∑ b : β, ∑ a : α, Real.negMulLog ((μ.map (fun ω => (f ω, g ω))).p (a, b)) := by
    unfold H ent
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold Hcond
  rw [hpair, H, ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < (μ.map g).p b
  · simp only [hb, ↓reduceDIte, condDist, ent, Finset.mul_sum]
    have hq_ne : (μ.map g).p b ≠ 0 := hb.ne'
    have hterm : ∀ a : α, (μ.map g).p b *
        Real.negMulLog ((μ.map (fun ω => (f ω, g ω))).p (a, b) / (μ.map g).p b) =
        Real.negMulLog ((μ.map (fun ω => (f ω, g ω))).p (a, b)) +
        (μ.map (fun ω => (f ω, g ω))).p (a, b) * Real.log ((μ.map g).p b) := by
      intro a
      set p := (μ.map (fun ω => (f ω, g ω))).p (a, b)
      set q := (μ.map g).p b
      by_cases hp : p = 0
      · simp [hp]
      · simp only [Real.negMulLog, Real.log_div hp hq_ne]
        field_simp [hq_ne]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hmarg b, Real.negMulLog]
    ring
  · simp only [hb, ↓reduceDIte]
    have hq0 : (μ.map g).p b = 0 := le_antisymm (le_of_not_gt hb) ((μ.map g).nonneg b)
    have hp0 : ∀ a : α, (μ.map (fun ω => (f ω, g ω))).p (a, b) = 0 := by
      intro a
      have hle : (μ.map (fun ω => (f ω, g ω))).p (a, b) ≤ (μ.map g).p b := by
        rw [← hmarg b]
        exact Finset.single_le_sum (fun x _ => (μ.map (fun ω => (f ω, g ω))).nonneg (x, b)) (Finset.mem_univ a)
      linarith [(μ.map (fun ω => (f ω, g ω))).nonneg (a, b)]
    simp [hq0, hp0]

lemma Hcond_nonneg [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) : 0 ≤ Hcond μ f g := by
  rw [Hcond_eq_sum_condDist]
  refine Finset.sum_nonneg fun b _ => ?_
  split_ifs with hb
  · exact mul_nonneg hb.le (ent_nonneg _)
  · exact le_rfl

end FinDist

end FranklUnionClosedEntropy
