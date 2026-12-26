import AlgebraicLifting.Convex.LatticeDegree

/-! Recover the vanishing volume difference by dividing the lattice
difference by the power of the original dimension. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

variable {α : Type}

omit [Fintype ι] in
theorem sum_compact (P : α → Set (ι → ℝ)) (hc : ∀ i, IsCompact (P i)) (s : Finset α) :
    IsCompact (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact isCompact_singleton
  | insert i s hi ih => rw [sum_insert hi]; exact (hc i).add ih

omit [Fintype ι] in
theorem sum_nonempty (P : α → Set (ι → ℝ)) (hc : ∀ i, (P i).Nonempty) (s : Finset α) :
    (∑ i ∈ s, P i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Set.singleton_nonempty _
  | insert i s hi ih => rw [sum_insert hi]; exact (hc i).add ih

def volumeDiff [Fintype α] (P : α → Set (ι → ℝ)) : ℝ :=
  ∑ s ∈ (univ : Finset α).powerset,
    (-1 : ℝ) ^ (Fintype.card α - s.card) * volume.real (∑ i ∈ s, P i)

theorem pad_offset (P : Option ι → MixedVolume.Poly ι) (a : Option ι →₀ ℕ) :
    ∃ B : Set (ι → ℝ), IsCompact B ∧ (∃ x : ι → ℕ, embed x ∈ B) ∧
      cell (fun i => padded (P i)) 0 a = padMap ι '' B := by
  refine ⟨∑ i, (a i : ℝ) • (P i).body,
    sum_compact _ (fun i => (P i).compact.smul _) _,?_,?_⟩
  · choose v hv using fun i => (P i).ne
    refine ⟨∑ i, a i • v i, (Set.mem_finsetSum _ _ _).mpr
      ⟨fun i => (a i : ℝ) • embed (v i),fun {i} _ => Set.smul_mem_smul_set (hull_mem (hv i)),?_⟩⟩
    ext j
    simp [embed,nsmul_eq_mul]
  simp only [cell,zero_add,region,Set.image_finsetSum,pad_smul,padded_body]

theorem lattice_degree (P : Option ι → MixedVolume.Poly ι) :
    volumeDiff (fun i => (P i).body) = 0 := by
  let D := fun i => padded (P i)
  obtain ⟨a,ha⟩ := flat_difference D (padded_mixed_zero P)
  obtain ⟨B,hc,hb,he⟩ := pad_offset P a
  let H := fun N : ℕ => diffAt (fun i => N • step i) univ
    (fun n => (latticeCount (cell D 0 n) : ℝ)) a / (N:ℝ)^Fintype.card ι
  have h : Tendsto H atTop (𝓝 (volumeDiff fun i => (P i).body)) := by
    simp only [H,volumeDiff,diffAt,card_univ,sum_div,mul_div_assoc,cell_boundary,
      D,he,padded_body,← Set.image_finsetSum,← pad_smul,← Set.image_add,lattice_pad]
    refine tendsto_finsetSum _ (fun s _ => tendsto_const_nhds.mul ?_)
    refine latticeLimit _ _ hc (sum_compact _ (fun i => (P i).compact) s)
      (convex_sum _ (fun i _ => (P i).conv)) hb ?_
    intro x hx
    obtain ⟨f,hf,rfl⟩ := (Set.mem_finsetSum _ _ _).mp hx
    exact sum_nonneg (fun i hi => (P i).pos (hf hi))
  exact tendsto_nhds_unique h (by simpa only [H,ha,zero_div] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))))

end AlgebraicLifting.Convex
