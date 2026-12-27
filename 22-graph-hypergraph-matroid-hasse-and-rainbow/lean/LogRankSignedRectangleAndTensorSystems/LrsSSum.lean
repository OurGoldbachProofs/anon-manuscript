import LogRankSignedRectangleAndTensorSystems.LrsSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M N : Matrix X Y ℝ} {m n : ℕ}

theorem add_sumTiles (h : HasSumTiles M m) (g : HasSumTiles N n) :
    HasSumTiles (M + N) (m + n) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  have k : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rw [← k]
  apply sumTiles_of_family (Sum.elim a c) (Sum.elim b d)
  rw [Fintype.sum_sum_type, e, f]
  rfl

theorem add_signedTiles (h : HasSignedTiles M m) (g : HasSignedTiles N n) :
    HasSignedTiles (M + N) (m + n) := by
  obtain ⟨a,b,s,hs,e⟩ := h
  obtain ⟨c,d,t,ht,f⟩ := g
  have k : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rw [← k]
  apply signedTiles_of_family (Sum.elim a c) (Sum.elim b d) (Sum.elim s t)
  · rintro (i|i)
    · exact hs i
    · exact ht i
  · rw [Fintype.sum_sum_type, e, f]
    rfl

theorem neg_signedTiles (h : HasSignedTiles M n) : HasSignedTiles (-M) n := by
  obtain ⟨a,b,s,hs,e⟩ := h
  refine ⟨a,b,fun i => -s i,fun i => ?_,?_⟩
  · rcases hs i with hi|hi <;> simp [hi]
  · simp only [e, neg_smul, Finset.sum_neg_distrib]

theorem sub_signedTiles (h : HasSumTiles M m) (g : HasSumTiles N n) :
    HasSignedTiles (M - N) (m + n) := by
  rw [sub_eq_add_neg]
  exact add_signedTiles (signed_of_sumTiles h) (neg_signedTiles (signed_of_sumTiles g))

theorem srr_subadditive [Fintype X] (h : Binary M) (g : Binary N) :
    srr (M + N) ≤ srr M + srr N :=
  srr_le (add_signedTiles (srr_spec h) (srr_spec g))

theorem nrr_subadditive [Fintype X] (h : Binary M) (g : Binary N) :
    nrr (M + N) ≤ nrr M + nrr N :=
  nrr_le (add_sumTiles (nrr_spec h) (nrr_spec g))

theorem srr_difference [Fintype X] (h : Binary M) (g : Binary N) :
    srr (M - N) ≤ srr M + srr N := by
  rw [sub_eq_add_neg]
  exact srr_le (add_signedTiles (srr_spec h) (neg_signedTiles (srr_spec g)))

end LogRankSignedRectangleAndTensorSystems
