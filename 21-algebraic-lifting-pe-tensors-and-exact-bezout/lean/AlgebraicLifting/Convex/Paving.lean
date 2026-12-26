import Mathlib

/-! Finite unions assembled by successive coordinate cuts. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Set Filter Topology
open scoped Pointwise
variable {ι : Type} [Fintype ι]

variable {P Q : Set (ι → ℝ)}

inductive Paved {α : Type} : Set (α → ℝ) → Prop
  | empty : Paved ∅
  | box (a b : α → ℝ) : Paved (Icc a b)
  | join {S T : Set (α → ℝ)} (i : α) (r : ℝ)
      (lo : ∀ x ∈ S, x i ≤ r) (hi : ∀ x ∈ T, r ≤ x i)
      (left : Paved S) (right : Paved T) : Paved (S ∪ T)

omit [Fintype ι] in
theorem Paved.compact (h : Paved P) : IsCompact P := by
  induction h with
  | empty => exact isCompact_empty
  | box => exact isCompact_Icc
  | join _ _ _ _ _ _ a b => exact a.union b

theorem split_volume (h : IsCompact P) (k : IsCompact Q) (i : ι) (r : ℝ)
    (lo : ∀ x ∈ P, x i ≤ r) (hi : ∀ x ∈ Q, r ≤ x i) :
    volume.real (P ∪ Q) = volume.real P + volume.real Q := by
  apply measureReal_union₀ k.measurableSet.nullMeasurableSet _ h.measure_ne_top k.measure_ne_top
  exact measure_mono_null (fun x hx => le_antisymm (lo x hx.1) (hi x hx.2))
    (Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i r)

omit [Fintype ι] in
theorem lower_box (a b : ι → ℝ) (i : ι) (t : ℝ) [DecidableEq ι] :
    Icc a b ∩ {x | x i ≤ t} = Icc a (Function.update b i (min (b i) t)) := by
  ext x
  constructor
  · rintro ⟨⟨ha,hb⟩,ht⟩
    refine ⟨ha,fun j => ?_⟩
    by_cases e : j = i
    · subst j; rw [Function.update_self]; exact le_min (hb i) ht
    rw [Function.update_of_ne e]; exact hb j
  · rintro ⟨ha,hb⟩
    have h := hb i
    rw [Function.update_self] at h
    refine ⟨⟨ha,fun j => ?_⟩, (le_min_iff.mp h).2⟩
    by_cases e : j = i
    · subst j; exact (le_min_iff.mp h).1
    simpa only [Function.update_of_ne e] using hb j

omit [Fintype ι] in
theorem upper_box (a b : ι → ℝ) (i : ι) (t : ℝ) [DecidableEq ι] :
    Icc a b ∩ {x | t ≤ x i} = Icc (Function.update a i (max (a i) t)) b := by
  ext x
  constructor
  · rintro ⟨⟨ha,hb⟩,ht⟩
    refine ⟨fun j => ?_,hb⟩
    by_cases e : j = i
    · subst j; rw [Function.update_self]; exact max_le (ha i) ht
    rw [Function.update_of_ne e]; exact ha j
  · rintro ⟨ha,hb⟩
    have h := ha i
    rw [Function.update_self] at h
    refine ⟨⟨fun j => ?_,hb⟩, (max_le_iff.mp h).2⟩
    by_cases e : j = i
    · subst j; exact (max_le_iff.mp h).1
    simpa only [Function.update_of_ne e] using ha j

omit [Fintype ι] in
theorem Paved.clip (h : Paved P) (S : Set (ι → ℝ))
    (hb : ∀ a b, Paved (Icc a b ∩ S)) : Paved (P ∩ S) := by
  induction h with
  | empty => rw [empty_inter]; exact .empty
  | box a b => exact hb a b
  | join j r l u _ _ ih ik =>
    rw [union_inter_distrib_right]
    exact .join j r (fun x hx => l x hx.1) (fun x hx => u x hx.1) ih ik

theorem Paved.cdf (h : Paved P) (i : ι) :
    Continuous (fun t : ℝ => volume.real (P ∩ {x | x i ≤ t})) := by
  classical
  induction h with
  | empty => simp; exact continuous_const
  | box a b =>
    simp only [lower_box, Measure.real, Real.volume_Icc_pi, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal']
    apply continuous_finsetProd
    intro j _
    by_cases e : j = i
    · subst j; simp only [Function.update_self]; fun_prop
    simp only [Function.update_of_ne e]; exact continuous_const
  | @join S T j r l u p q ih ik =>
    convert ih.add ik using 1
    funext t
    rw [union_inter_distrib_right]
    have hc : IsClosed {x : ι → ℝ | x i ≤ t} := isClosed_le (continuous_apply i) (continuous_const (y := t))
    exact split_volume (p.compact.inter_right hc) (q.compact.inter_right hc)
      j r (fun x hx => l x hx.1) (fun x hx => u x hx.1)

theorem Paved.cut (h : Paved P) (i : ι) {v : ℝ} (hv : 0 ≤ v) (hl : v ≤ volume.real P) :
    ∃ (S T : Set (ι → ℝ)) (t : ℝ), Paved S ∧ Paved T ∧ S ∪ T = P ∧
      (∀ x ∈ S, x i ≤ t) ∧ (∀ x ∈ T, t ≤ x i) ∧ volume.real S = v ∧
      S = P ∩ {x | x i ≤ t} ∧ T = P ∩ {x | t ≤ x i} := by
  classical
  obtain ⟨a,ha⟩ := (h.compact.image (continuous_apply i)).bddBelow
  obtain ⟨b,hb⟩ := (h.compact.image (continuous_apply i)).bddAbove
  have e₁ : P ∩ {x | x i ≤ a - 1} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact (not_le.mpr (sub_one_lt a)) (le_trans (ha (mem_image_of_mem _ hx.1)) hx.2)
  have e₂ : P ∩ {x | x i ≤ b} = P := inter_eq_self_of_subset_left
    (fun _ hx => hb (mem_image_of_mem _ hx))
  obtain ⟨t,ht⟩ := intermediate_value_univ (a-1) b (h.cdf i)
    (show v ∈ Icc _ _ from ⟨by simpa [e₁] using hv,by simpa [e₂] using hl⟩)
  refine ⟨P ∩ {x | x i ≤ t},P ∩ {x | t ≤ x i},t,
    h.clip _ (fun a b => by rw [lower_box]; exact .box _ _),
    h.clip _ (fun a b => by rw [upper_box]; exact .box _ _),?_,
    fun _ hx => hx.2, fun _ hx => hx.2,ht,rfl,rfl⟩
  ext x
  simp only [mem_union,mem_inter_iff,mem_ofPred_eq,← and_or_left,le_total,and_true]

end AlgebraicLifting.Convex
