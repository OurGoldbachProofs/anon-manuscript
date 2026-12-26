import AllGenusPrimeTwist.PointCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusPrimeTwist.Frequency.Pencil

open Matrix Set Submodule

variable {K : Type} [Field K] {σ ι τ : Type}

/-- A restriction retaining the full row rank retains the entire row space. -/
theorem span_of_rank [Fintype σ] [Fintype ι] [Fintype τ]
    (T : Matrix σ τ K) (e : ι → σ) (hr : (T.submatrix e id).rank = T.rank) :
    span K (range (T.row ∘ e)) = span K (range T.row) := by
  apply Submodule.eq_of_le_of_finrank_le (span_mono (range_comp_subset_range e T.row))
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row] at hr
  exact hr.ge

/-- On a chart with a maximal principal minor, only its equations need to be tested. -/
theorem principalKernel [Fintype σ] [Fintype ι] [DecidableEq ι]
    (T : Matrix σ σ K) (e : ι → σ) (he : (T.submatrix e e).det ≠ 0)
    (hr : T.rank = Fintype.card ι) (x : σ → K) (hx : ∀ i, T.mulVec x (e i) = 0) :
    T.mulVec x = 0 := by
  have hle : (T.submatrix e e).rank ≤ (T.submatrix e id).rank :=
    (T.submatrix e id).rank_submatrix_le id e
  rw [rank_of_det_ne_zero he, ← hr] at hle
  have hs := span_of_rank T e (le_antisymm (T.rank_submatrix_le e id) hle)
  funext i
  have hi : T.row i ∈ span K (range (T.row ∘ e)) :=
    hs.symm ▸ (subset_span (mem_range_self i) : T.row i ∈ span K (range T.row))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hi
  change T.row i ⬝ᵥ x = 0
  rw [← hc, sum_dotProduct]
  exact Finset.sum_eq_zero fun j _ => by
    rw [smul_dotProduct]
    exact (congrArg (c j • ·) (hx j)).trans (smul_zero _)

/-- Restricting a row basis of a symmetric matrix to its own index set
gives an invertible principal block, including in characteristic two. -/
theorem principal_of_basis [Fintype σ] [Fintype ι] [DecidableEq ι]
    (T : Matrix σ σ K) (ht : T.transpose = T) (e : ι → σ)
    (hli : LinearIndependent K (T.row ∘ e))
    (hsp : span K (range (T.row ∘ e)) = span K (range T.row)) :
    (T.submatrix e e).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card]
  have hmap := congrArg (Submodule.map (LinearMap.funLeft K K e)) hsp
  rw [map_span, map_span, ← range_comp, ← range_comp] at hmap
  change span K (range (T.submatrix e e).row) =
    span K (range (T.submatrix id e).row) at hmap
  rw [rank_eq_finrank_span_row, hmap, ← rank_eq_finrank_span_row, ← rank_transpose,
    transpose_submatrix, ht]
  exact LinearIndependent.rank_matrix (M := T.submatrix e id) hli

/-- Extend the specified basis of lower rows using only upper rows. -/
theorem extendLower [Fintype σ] [Fintype ι] [Fintype τ]
    (M : Matrix σ σ K) (C : Matrix ι σ K) (f : τ → ι) (hf : Function.Injective f)
    (hs : LinearIndependent K (C.submatrix f id).row) (hr : C.rank = Fintype.card τ) :
    let T := fromBlocks M C.transpose C 0
    ∃ P : Finset σ,
      let e := Sum.map (fun i : ↥P => i.val) f
      LinearIndependent K (T.row ∘ e) ∧ span K (range (T.row ∘ e)) = span K (range T.row) := by
  classical
  let T := fromBlocks M C.transpose C 0
  let g : τ → σ ⊕ ι := Sum.inr ∘ f
  have hg : Function.Injective g := Sum.inr_injective.comp hf
  have hli : LinearIndepOn K T.row (range g) := by
    rw [linearIndepOn_range_iff hg]
    exact LinearIndependent.of_comp (LinearMap.funLeft K K Sum.inl) hs
  let S : Set (σ ⊕ ι) := range g ∪ range Sum.inl
  obtain ⟨b, hb, hgb, hsp, hbLI⟩ := exists_linearIndepOn_extension hli
    (show range g ⊆ S from subset_union_left)
  let P := (Sum.inl ⁻¹' b).toFinset
  let e := Sum.map (fun i : ↥P => i.val) f
  have he : range e = b := by
    ext i
    constructor
    · rintro ⟨j | j, rfl⟩
      · exact (Set.mem_toFinset (s := Sum.inl ⁻¹' b) (a := j.val)).mp j.property
      · exact hgb (mem_range_self j)
    · intro hi
      cases i with
      | inl j => exact ⟨Sum.inl ⟨j, Set.mem_toFinset.mpr hi⟩, rfl⟩
      | inr j =>
        rcases hb hi with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨Sum.inr k, hk⟩
        · cases hk
  refine ⟨P, (linearIndepOn_range_iff
    (show Function.Injective e from Sum.map_injective.mpr ⟨Subtype.val_injective, hf⟩) T.row).mp
      (he.symm ▸ hbLI), ?_⟩
  change span K (range (T.row ∘ e)) = span K (range T.row)
  apply le_antisymm (span_mono (range_comp_subset_range e T.row))
  rw [Set.range_comp, he]
  apply span_le.mpr
  rintro _ ⟨i | i, rfl⟩
  · exact hsp ⟨_, Or.inr (mem_range_self i), rfl⟩
  · let L : (σ → K) →ₗ[K] (σ ⊕ ι → K) :=
      { toFun := fun x => Sum.elim x 0
        map_add' := by intro x y; ext j; cases j <;> simp
        map_smul' := by intro a x; ext j; cases j <;> simp }
    have hL : L ∘ C.row = T.row ∘ Sum.inr := by
      ext j k
      cases k <;> rfl
    have hC := span_of_rank C f (hs.rank_matrix.trans hr.symm)
    have hm := congrArg (Submodule.map L) hC
    rw [map_span, map_span, ← range_comp, ← range_comp, ← Function.comp_assoc, hL] at hm
    have hmem : (T.row ∘ Sum.inr) i ∈ span K (range (T.row ∘ Sum.inr)) :=
      subset_span (mem_range_self i)
    rw [← hm] at hmem
    exact (span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact hsp ⟨_, Or.inl (mem_range_self j), rfl⟩) : span K (range ((T.row ∘ Sum.inr) ∘ f))
        ≤ span K (T.row '' b)) hmem

variable {n m : ℕ}

/-- Select the additional top coordinates, keeping the constant row and
all previously chosen lower rows in the principal minor. -/
theorem selectPrincipal (A : Pencil K n m) {d r : ℕ} {p : (Fin n → K) × (Fin m → K)}
    {I : Finset (Fin m)} (hp : A.inStratum d r p) (hI : I.card = d)
    (hs : LinearIndependent K
      ((A.C p.1 p.2).submatrix (Option.map (fun i : ↥I => i.val)) id).row) :
    ∃ P : Finset (Fin n), P.card = d+r+1 ∧
      ((Matrix.fromBlocks (A.M p.1) (A.C p.1 p.2).transpose (A.C p.1 p.2) 0).submatrix
        (Sum.map (fun i : ↥P => i.val) (Option.map (fun i : ↥I => i.val)))
        (Sum.map (fun i : ↥P => i.val) (Option.map (fun i : ↥I => i.val)))).det ≠ 0 := by
  let f := Option.map (fun i : ↥I => i.val)
  let T := Matrix.fromBlocks (A.M p.1) (A.C p.1 p.2).transpose (A.C p.1 p.2) 0
  have ht : T.transpose = T := by
    simp [T, M, Matrix.fromBlocks_transpose, add_comm]
  obtain ⟨P, hli, hsp⟩ := extendLower (A.M p.1) (A.C p.1 p.2) f
    (Option.map_injective Subtype.val_injective) hs (by simpa [hI] using hp.1)
  let e := Sum.map (fun i : ↥P => i.val) f
  refine ⟨P, ?_, principal_of_basis T ht e hli hsp⟩
  have hcard : T.rank = Fintype.card (↥P ⊕ Option ↥I) := by
    rw [rank_eq_finrank_span_row, ← hsp]
    exact (LinearIndependent.rank_matrix (M := T.submatrix e id) hli |>.symm.trans
      (T.submatrix e id).rank_eq_finrank_span_row).symm
  rw [show T.rank = 2 * (d + 1) + r from hp.2.1] at hcard
  simp [hI] at hcard
  omega

end AllGenusPrimeTwist.Frequency.Pencil
