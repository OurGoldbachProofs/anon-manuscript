import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Matrix Module LinearMap
variable {K L I J : Type} [Field K] [Field L] [Fintype I] [Fintype J]

/-- Split rank factorization. No algebraic closure or infinite field needed. -/
theorem split_factor (A : Matrix I J K) :
    ∃ (B : Matrix I (Fin A.rank) K) (C : Matrix (Fin A.rank) J K)
      (D : Matrix (Fin A.rank) I K) (E : Matrix J (Fin A.rank) K),
      B * C = A ∧ D * B = 1 ∧ C * E = 1 := by
  classical
  let f := A.mulVecLin
  let e : f.range ≃ₗ[K] Fin A.rank → K := (finBasis K f.range).equivFun
  let b := f.range.subtype.comp e.symm.toLinearMap
  let c := e.toLinearMap.comp f.rangeRestrict
  have hb : Function.Injective b := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hc : Function.Surjective c := by
    intro x
    obtain ⟨y, hy⟩ := (e.symm x).property
    have he : f.rangeRestrict y = e.symm x := Subtype.ext hy
    exact ⟨y, (congrArg e he).trans (e.apply_symm_apply x)⟩
  obtain ⟨d, hd⟩ := b.exists_leftInverse_of_injective (ker_eq_bot.mpr hb)
  obtain ⟨g, hg⟩ := c.exists_rightInverse_of_surjective (range_eq_top.mpr hc)
  refine ⟨toMatrix' b, toMatrix' c, toMatrix' d, toMatrix' g, ?_, ?_, ?_⟩
  · have eq : b.comp c = Matrix.toLin' A := by
      rw [toLin'_apply']
      apply LinearMap.ext
      intro x
      change (e.symm (e (f.rangeRestrict x))).val = f x
      rw [e.symm_apply_apply]
      rfl
    rw [← toMatrix'_comp, eq, toMatrix'_toLin']
  · rw [← toMatrix'_comp, hd, toMatrix'_id]
  · rw [← toMatrix'_comp, hg, toMatrix'_id]

theorem extension_rank (ι : K →+* L) (A : Matrix I J K) :
    (A.map ι).rank = A.rank := by
  obtain ⟨B, C, D, E, h, hD, hE⟩ := split_factor A
  have h1 : D * A * E = 1 := by
    refine (congrArg (fun M : Matrix I J K => D * M * E) h.symm).trans ?_
    rw [← Matrix.mul_assoc, hD, Matrix.one_mul, hE]
  have h2 : D.map ι * A.map ι * E.map ι = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero ι) (map_one ι)]
  apply le_antisymm
  · have h3 : B.map ι * C.map ι = A.map ι := by rw [← Matrix.map_mul, h]
    rw [← h3]
    exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (Fintype.card_fin _).le)
  · have h4 := (rank_mul_le_left (D.map ι * A.map ι) (E.map ι)).trans
      (rank_mul_le_right _ _)
    rwa [h2, Matrix.rank_one, Fintype.card_fin] at h4

end OddPrimeSelmerLifting
