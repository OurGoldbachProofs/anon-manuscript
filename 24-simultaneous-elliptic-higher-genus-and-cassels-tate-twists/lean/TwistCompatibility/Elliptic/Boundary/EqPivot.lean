import TwistCompatibility.Elliptic.Boundary.EqFourier

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Module Submodule
open scoped Classical
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] {a b c n m g l : ℕ}

/-- Select an ordered basis from a list of columns, with all remaining
columns in a complementary index set. -/
theorem column_split (V : Matrix (Fin a) (Fin b) K) :
    ∃ (m : ℕ) (e : Fin V.rank ⊕ Fin m ≃ Fin b),
      let P := V.submatrix id (e ∘ Sum.inl)
      Function.Injective P.mulVec ∧ LinearMap.range P.mulVecLin = LinearMap.range V.mulVecLin := by
  obtain ⟨s,_,_,hsp,hli⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn K V.col ∅ from linearIndepOn_empty K V.col) (Set.empty_subset Set.univ)
  have hs : span K (Set.range (V.col ∘ (Subtype.val : ↥s → Fin b))) =
      span K (Set.range V.col) := by
    rw [Set.range_comp,Subtype.range_coe]
    apply le_antisymm (span_mono (Set.image_subset_range V.col s))
    apply span_le.mpr
    rwa [Set.image_univ] at hsp
  have hr : Fintype.card ↥s = V.rank := by
    rw [rank_eq_finrank_span_cols,← hs]
    exact (finrank_span_eq_card hli.linearIndependent_restrict).symm
  let f := (Fintype.equivFinOfCardEq hr).symm
  let m := Fintype.card {i // i ∉ s}
  let e : Fin V.rank ⊕ Fin m ≃ Fin b :=
    (f.sumCongr (Fintype.equivFin {i // i ∉ s}).symm).trans (Equiv.sumCompl (· ∈ s))
  refine ⟨m,e,?_⟩
  intro P
  have he : P.col = (V.col ∘ Subtype.val) ∘ f := rfl
  rw [mulVec_injective_iff,range_mulVecLin,range_mulVecLin,he,
    f.surjective.range_comp]
  exact ⟨hli.linearIndependent_restrict.comp f f.injective,hs⟩

theorem split_vector (V : Matrix (Fin a) (Fin b) K) (e : Fin l ⊕ Fin m ≃ Fin b)
    (u : Col K b) :
    V *ᵥ u = V.submatrix id (e ∘ Sum.inl) *ᵥ (u ∘ e ∘ Sum.inl) +
      V.submatrix id (e ∘ Sum.inr) *ᵥ (u ∘ e ∘ Sum.inr) := by
  funext i
  simp only [mulVec,dotProduct,Pi.add_apply,← Equiv.sum_comp e,Fintype.sum_sum_type]
  rfl

theorem projection (P : Matrix (Fin a) (Fin l) K) (hi : Function.Injective P.mulVec) :
    ∃ R : Matrix (Fin l) (Fin a) K, ∀ x, R *ᵥ P *ᵥ x = x := by
  obtain ⟨R,hR⟩ := P.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.toMatrix' R, fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact LinearMap.congr_fun hR x

theorem residual_rank (U : Matrix (Fin a) (Fin n) K) (V : Matrix (Fin a) (Fin b) K)
    (P : Matrix (Fin a) (Fin l) K) (R : Matrix (Fin l) (Fin a) K)
    (hr : ∀ x, R *ᵥ P *ᵥ x = x)
    (hp : LinearMap.range P.mulVecLin = LinearMap.range V.mulVecLin) :
    (fromCols U V).rank = (U - P * (R * U)).rank + V.rank := by
  let T := U - P * (R * U)
  have hm (x : Col K n) : T *ᵥ x = U *ᵥ x - P *ᵥ R *ᵥ U *ᵥ x := by
    rw [show T = U - P * (R * U) from rfl,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  have ht : LinearMap.range (fromCols U V).mulVecLin =
      LinearMap.range T.mulVecLin ⊔ LinearMap.range P.mulVecLin := by
    have hb (x : Col K n) (y : Col K b) :
        (fromCols U V).mulVecLin (Sum.elim x y) = U *ᵥ x + V *ᵥ y := by
      rw [mulVecLin_apply,fromCols_mulVec]
      rfl
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      rw [mulVecLin_apply,fromCols_mulVec]
      refine add_mem ?_ ((le_sup_right : LinearMap.range P.mulVecLin ≤
        LinearMap.range T.mulVecLin ⊔ LinearMap.range P.mulVecLin)
          (by rw [hp]; exact ⟨_,rfl⟩))
      let x := z ∘ Sum.inl
      apply Submodule.mem_sup.mpr
      refine ⟨T *ᵥ x,⟨x,rfl⟩,P *ᵥ R *ᵥ U *ᵥ x,⟨_,rfl⟩,?_⟩
      rw [hm,sub_add_cancel]
    · apply sup_le
      · rintro _ ⟨x,rfl⟩
        have hy : P *ᵥ R *ᵥ U *ᵥ x ∈ LinearMap.range V.mulVecLin := by
          rw [← hp]; exact ⟨_,rfl⟩
        obtain ⟨y,hy⟩ := hy
        refine ⟨Sum.elim x (-y),?_⟩
        rw [hb,mulVec_neg,mulVecLin_apply,hm,← hy,mulVecLin_apply,sub_eq_add_neg]
      · rw [hp]
        rintro _ ⟨y,rfl⟩
        exact ⟨Sum.elim 0 y,by rw [hb,mulVec_zero,zero_add]; rfl⟩
  have hd : LinearMap.range T.mulVecLin ⊓ LinearMap.range P.mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,hx⟩,⟨y,rfl⟩⟩
    have hy := congrArg R.mulVec hx
    rw [mulVecLin_apply,mulVecLin_apply,hm,mulVec_sub,hr,hr,sub_self] at hy
    rw [← hy,map_zero]
    exact zero_mem _
  have h := finrank_sup_add_finrank_inf_eq (LinearMap.range T.mulVecLin) (LinearMap.range P.mulVecLin)
  rw [← ht,hd,finrank_bot,add_zero,hp] at h
  exact h

end TwistCompatibility.Elliptic.Boundary.EqNine
