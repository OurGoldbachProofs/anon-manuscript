import AlgebraicLifting.Convex.GridApproximation

/-! The top volume difference is invariant under an arbitrary offset. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

variable {α : Type} {P Q : Set (ι → ℝ)}

/-- Nonempty compact convex set, with no interior requirement. -/
structure Body {α : Type} (S : Set (α → ℝ)) : Prop where
  compact : IsCompact S
  convex : Convex ℝ S
  ne : S.Nonempty

omit [Fintype ι] in
theorem Body.add (h : Body P) (k : Body Q) : Body (P+Q) :=
  ⟨h.compact.add k.compact,h.convex.add k.convex,h.ne.add k.ne⟩

omit [Fintype ι] in
theorem Body.smul (h : Body P) (t : ℝ) : Body (t • P) :=
  ⟨h.compact.smul _,h.convex.smul _,h.ne.image _⟩

omit [Fintype ι] in
theorem Body.zero : Body (0 : Set (ι → ℝ)) :=
  ⟨isCompact_singleton,convex_singleton _,Set.singleton_nonempty _⟩

omit [Fintype ι] in
theorem Body.sum (A : α → Set (ι → ℝ)) (h : ∀ i, Body (A i)) (s : Finset α) :
    Body (∑ i ∈ s, A i) :=
  ⟨sum_compact _ (fun i => (h i).compact) _,convex_sum _ (fun i _ => (h i).convex),
    sum_nonempty _ (fun i => (h i).ne) _⟩

theorem translate_volume (v : ι → ℝ) (S : Set (ι → ℝ)) :
    volume.real ({v} + S) = volume.real S := by
  rw [Set.singleton_add]
  exact congrArg ENNReal.toReal (measure_vadd volume v S)

theorem translated_grid (h : Body P) :
    ∃ Q : ℕ → MixedVolume.Poly ι, ∃ v : ℕ → ι → ℝ, ∀ n : ℕ,
      (n:ℝ) • P ⊆ {v n} + (Q n).body ∧
      {v n} + (Q n).body ⊆ (n:ℝ) • P + Set.Icc (-1) 1 := by
  have H (n : ℕ) : ∃ S : MixedVolume.Poly ι, ∃ w : ι → ℝ,
      (n:ℝ) • P ⊆ {w} + S.body ∧ {w} + S.body ⊆ (n:ℝ) • P + Set.Icc (-1) 1 := by
    let A := (n:ℝ) • P
    have k : Body A := h.smul _
    obtain ⟨w,hw⟩ := k.compact.isBounded.bddBelow
    have m : Body ({-w} + A) :=
      Body.add ⟨isCompact_singleton,convex_singleton _,Set.singleton_nonempty _⟩ k
    obtain ⟨S,hl,hu⟩ := grid_envelope m.compact m.convex m.ne (by
      rintro _ ⟨_,rfl,y,hy,rfl⟩
      change 0 ≤ -w + y
      rw [add_comm,← sub_eq_add_neg]; exact sub_nonneg.mpr (hw hy))
    have e : ({w} : Set (ι → ℝ)) + ({-w} + A) = A := by
      rw [← add_assoc,Set.singleton_add_singleton,add_neg_cancel,show ({0} : Set (ι → ℝ)) = 0 from rfl,zero_add]
    refine ⟨S,w,?_,?_⟩
    · exact e.ge.trans (Set.add_subset_add Set.Subset.rfl hl)
    apply (Set.add_subset_add Set.Subset.rfl hu).trans
    rw [← add_assoc,e]
  choose Q v hq using H
  exact ⟨Q,v,hq⟩

theorem grid_limit [Fintype α] (A : α → Set (ι → ℝ)) (h : ∀ i, Body (A i)) :
    ∃ Q : ℕ → α → MixedVolume.Poly ι, Tendsto
      (fun N => volumeDiff (fun i => (Q N i).body) / (N:ℝ)^Fintype.card ι)
      atTop (𝓝 (volumeDiff A)) := by
  classical
  choose Q v hq using fun i => translated_grid (h i)
  refine ⟨fun n i => Q i n,?_⟩
  simp only [volumeDiff,sum_div,mul_div_assoc]
  refine tendsto_finsetSum _ (fun s _ => tendsto_const_nhds.mul ?_)
  let R := fun n i => ({v i n} : Set (ι → ℝ)) + (Q i n).body
  have he (n) : volume.real (∑ i ∈ s, R n i) = volume.real (∑ i ∈ s, (Q i n).body) := by
    have hv (t : Finset α) : (∑ i ∈ t, ({v i n} : Set (ι → ℝ))) = {∑ i ∈ t, v i n} := by
      induction t using Finset.induction_on with
      | empty => rw [sum_empty,sum_empty]; rfl
      | insert i t hi ih => rw [sum_insert hi,ih,Set.singleton_add_singleton,sum_insert hi]
    unfold R
    rw [sum_add_distrib,hv,translate_volume]
  simp_rw [← he]
  refine envelope_limit (Body.sum A h s).compact
    (sum_compact (fun _ : α => Set.Icc (-1 : ι → ℝ) 1) (fun _ => isCompact_Icc) s) _
    (fun n => sum_compact _ (fun i => isCompact_singleton.add (Q i n).compact) _) ?_ ?_
  · intro n
    rw [smul_sum]
    exact sum_mono (fun i => (hq i n).1) s
  intro n
  rw [smul_sum,← sum_add_distrib]
  exact sum_mono (fun i => (hq i n).2) s

theorem volume_degree (A : Option ι → Set (ι → ℝ)) (h : ∀ i, Body (A i)) :
    volumeDiff A = 0 := by
  obtain ⟨Q,hq⟩ := grid_limit A h
  simp only [lattice_degree,zero_div] at hq
  exact tendsto_nhds_unique hq tendsto_const_nhds

theorem mixed_nonneg (A : ι → Set (ι → ℝ)) (h : ∀ i, Body (A i)) :
    0 ≤ mixedVolume A := by
  obtain ⟨Q,hq⟩ := grid_limit A h
  exact ge_of_tendsto hq (Eventually.of_forall fun n =>
    div_nonneg (mixedVolume_nonneg (Q n)) (by positivity))

def offset (Q : Set (ι → ℝ)) (A : ι → Set (ι → ℝ)) :=
  ∑ s ∈ (univ : Finset ι).powerset,
    (-1 : ℝ) ^ (Fintype.card ι - s.card) * volume.real (Q + ∑ i ∈ s, A i)

theorem offset_eq (A : ι → Set (ι → ℝ)) (h : ∀ i, Body (A i)) (k : Body Q) :
    offset Q A = mixedVolume A := by
  classical
  let D : Option ι → Set (ι → ℝ) := fun j => j.elim Q A
  have hd : volumeDiff D = 0 := volume_degree D (by rintro (_|i); exact k; exact h i)
  have he : (univ : Finset (Option ι)) = insert none (univ.image some) := by
    ext i; cases i <;> simp
  have hn (s : Finset ι) : none ∉ s.image some := by simp
  apply sub_eq_zero.mp
  rw [← hd,offset,mixedVolume,volumeDiff,he,sum_powerset_insert (hn univ),powerset_image,
    ← sum_add_distrib,sum_image (image_injective (Option.some_injective ι)).injOn,← sum_sub_distrib]
  refine sum_congr rfl (fun s _ => ?_)
  have hs := card_le_univ s
  rw [sum_insert (hn s),card_insert_of_notMem (hn s),card_image_of_injective _ (Option.some_injective ι),
    sum_image (Option.some_injective ι).injOn,Fintype.card_option,
    Nat.add_sub_add_right,show Fintype.card ι + 1 - s.card = Fintype.card ι - s.card + 1 by omega,
    pow_succ]
  simp only [D,Option.elim]
  ring

end AlgebraicLifting.Convex
