import TensorRigidity.SeparateProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

open Matrix Module

variable {K ι τ : Type*} [Field K] {s b : ℕ}

theorem basis_at {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (w : V) (u : Fin s) (hne : w ≠ 0) (hs : finrank K V = s) :
    ∃ A : Basis (Fin s) K V, A u = w := by
  classical
  have h : LinearIndepOn K id ({w} : Set V) :=
    (linearIndepOn_singleton_iff K).mpr hne
  let I := h.extend (Set.subset_univ _)
  let i : I := ⟨w, h.subset_extend (Set.subset_univ _) (Set.mem_singleton w)⟩
  let A : Basis I K V := Basis.extend h
  have : Finite I := Module.Finite.finite_basis A
  let : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin s := Fintype.equivFinOfCardEq ((finrank_eq_card_basis A).symm.trans hs)
  let f := e.trans (Equiv.swap (e i) u)
  have hf : f i = u := by simp [f]
  refine ⟨A.reindex f, ?_⟩
  rw [Basis.reindex_apply, f.symm_apply_eq.mpr hf.symm]
  exact Basis.extend_apply_self h i

variable [Fintype τ]

theorem extract_columns (M : Matrix ι τ K)
    (A : Basis (Fin s) K (LinearMap.range M.mulVecLin)) :
    ∃ Y : Matrix ι (Fin s) K, (∀ j, Y.col j = (A j).val) ∧ LinearIndependent K Y.col ∧
      LinearMap.range Y.mulVecLin = LinearMap.range M.mulVecLin := by
  let L := LinearMap.range M.mulVecLin
  let Y : Matrix ι (Fin s) K := Matrix.of (fun i j => (A j).val i)
  refine ⟨Y, fun _ => rfl, ?_, ?_⟩
  · exact A.linearIndependent.map' L.subtype L.ker_subtype
  rw [Matrix.range_mulVecLin]
  change Submodule.span K (Set.range (L.subtype ∘ A)) = L
  rw [Set.range_comp, ← Submodule.map_span, A.span_eq, Submodule.map_top, Submodule.range_subtype]

variable [Fintype ι]

theorem fix_range (M : Matrix ι τ K) (Y : Matrix ι (Fin s) K) (P : Matrix (Fin s) ι K)
    (hr : LinearMap.range Y.mulVecLin = LinearMap.range M.mulVecLin) (hp : P * Y = 1) :
    Y * P * M = M := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  have hm : M *ᵥ z ∈ LinearMap.range Y.mulVecLin := by
    rw [hr]
    exact ⟨z, rfl⟩
  obtain ⟨x, hx⟩ := hm
  change Y *ᵥ x = M *ᵥ z at hx
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hx,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, hp, Matrix.mul_one]

theorem factor_columns (M : Matrix ι τ K) (hs : M.rank = s)
    (A : Basis (Fin s) K (LinearMap.range M.mulVecLin)) :
    ∃ (Y : Matrix ι (Fin s) K) (D : Matrix (Fin s) τ K) (P : Matrix (Fin s) ι K),
      (∀ j, Y.col j = (A j).val) ∧ LinearIndependent K Y.col ∧ LinearIndependent K D.row ∧
      M = Y * D ∧ P * Y = 1 ∧ LinearMap.range Y.mulVecLin = LinearMap.range M.mulVecLin := by
  obtain ⟨Y,hy,hY,hr⟩ := extract_columns M A
  obtain ⟨P,hp⟩ := matrix_left_inverse Y hY
  let D := P * M
  have hm : M = Y * D := by
    dsimp [D]
    rw [← Matrix.mul_assoc, fix_range M Y P hr hp]
  refine ⟨Y,D,P,hy,hY,?_,hm,hp,hr⟩
  have hd : D.rank = s := le_antisymm (by simpa using D.rank_le_card_height)
    (hs.ge.trans (by rw [hm]; exact Matrix.rank_mul_le_right Y D))
  rw [Matrix.rank_eq_finrank_span_row] at hd
  exact linearIndependent_iff_card_eq_finrank_span.mpr ((Fintype.card_fin s).trans hd.symm)

end TensorRigidity.Separate
