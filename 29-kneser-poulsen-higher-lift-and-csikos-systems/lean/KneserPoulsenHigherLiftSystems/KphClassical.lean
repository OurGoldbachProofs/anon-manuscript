import KneserPoulsenHigherLiftSystems.KphDirect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem joint_card_bound (o : ι) (p q : ι → Space d) : joint o p q < Fintype.card ι := by
  classical
  let A := polar o (edm p) + polar o (edm q)
  let v : ι → ℝ := Pi.single o 1
  have hv : v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    funext j
    change A j o = 0
    simp [A,polar,edm]
  have hn : (⟨v,hv⟩ : LinearMap.ker A.mulVecLin) ≠ 0 := by
    intro h
    have he : v o = 0 := congrFun (congrArg Subtype.val h) o
    simp [v] at he
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    Module.finrank_pos_iff.mpr ⟨_,_,hn⟩
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) < _
  omega

theorem joint_span_bound (o : ι) (p q : ι → Space d) :
    joint o p q ≤ (polar o (edm p)).rank + (polar o (edm q)).rank := by
  let A := polar o (edm p)
  let B := polar o (edm q)
  have h := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  rw [← Matrix.mulVecLin_add] at h
  have he := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  change (A+B).rank ≤ A.rank + B.rank
  unfold Matrix.rank
  omega

theorem joint_plane (o : ι) (p q : ι → Space d) (hd : d ≤ 2) : joint o p q ≤ d+2 := by
  apply (joint_span_bound o p q).trans
  rw [polar_edm,polar_edm]
  have hp := gram_bound (anchor o p)
  have hq := gram_bound (anchor o q)
  rw [finrank_euclideanSpace_fin] at hp hq
  omega

/-- The plane and the small-cardinality theorem, on both closed-ball operations. -/
theorem classical_volume [NeZero d] [Nonempty ι] {p q : ι → Space d}
    (h : d ≤ 2 ∨ Fintype.card ι ≤ d+3)
    (hc : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    MeasureTheory.volume (⋃ i, Metric.closedBall (q i) (r i)) ≤
      MeasureTheory.volume (⋃ i, Metric.closedBall (p i) (r i)) ∧
    MeasureTheory.volume (⋂ i, Metric.closedBall (p i) (r i)) ≤
      MeasureTheory.volume (⋂ i, Metric.closedBall (q i) (r i)) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty ι)
  have hj : joint o p q ≤ d+2 := by
    rcases h with hd | hn
    · exact joint_plane o p q hd
    have := joint_card_bound o p q
    omega
  have ht := rank_volume o (Or.inl hj) hc r hr
  have uf (s : ι → Space d) : MeasureTheory.volume (⋃ i, Metric.closedBall (s i) (r i)) ≠ ⊤ :=
    (isCompact_iUnion (fun i => isCompact_closedBall (s i) (r i))).measure_lt_top.ne
  have hf (s : ι → Space d) : MeasureTheory.volume (⋂ i, Metric.closedBall (s i) (r i)) ≠ ⊤ :=
    (lt_of_le_of_lt (MeasureTheory.measure_mono
      (Set.iInter_subset (fun i => Metric.closedBall (s i) (r i)) o))
        MeasureTheory.measure_closedBall_lt_top).ne
  exact ⟨(ENNReal.toReal_le_toReal (uf q) (uf p)).mp ht.1,
    (ENNReal.toReal_le_toReal (hf p) (hf q)).mp ht.2⟩

end KneserPoulsenHigherLiftSystems
