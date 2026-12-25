import AlgebraicLifting.CharTwo.BorderedRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Transfer
open Matrix Set Submodule AlgebraicLifting.CharTwo.Frequency.Pencil
variable {ι K L : Type} [Fintype ι] [Field K] [Field L]

theorem rowBasis (T : Matrix ι ι K) :
    ∃ P : Finset ι, P.card = T.rank ∧
      LinearIndependent K (T.row ∘ (Subtype.val : ↥P → ι)) ∧
      span K (range (T.row ∘ (Subtype.val : ↥P → ι))) = span K (range T.row) := by
  classical
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension
    (v := T.row) (linearIndepOn_empty (R := K) (v := T.row)) (Set.empty_subset Set.univ)
  let P := s.toFinset
  have he : (P : Set ι) = s := Set.coe_toFinset _
  have hli : LinearIndependent K (T.row ∘ (Subtype.val : ↥P → ι)) := by
    change LinearIndepOn K T.row (P : Set ι)
    rwa [he]
  have hsp : span K (range (T.row ∘ (Subtype.val : ↥P → ι))) = span K (range T.row) := by
    rw [Set.range_comp, Subtype.range_coe, he]
    rw [Set.image_univ] at hs
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr hs)
  refine ⟨P, ?_, hli, hsp⟩
  rw [rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli, Fintype.card_coe]

theorem principal [DecidableEq ι] (T : Matrix ι ι K) (ht : Tᵀ = T) :
    ∃ P : Finset ι, P.card = T.rank ∧
      (T.submatrix (Subtype.val : ↥P → ι) Subtype.val).det ≠ 0 := by
  obtain ⟨P,hp,hi,hs⟩ := rowBasis T
  exact ⟨P,hp,principal_of_basis T ht _ hi hs⟩

theorem minor_le {τ : Type} [Fintype τ] [DecidableEq τ] (T : Matrix ι ι K) (e : τ → ι)
    (h : (T.submatrix e e).det ≠ 0) : Fintype.card τ ≤ T.rank := by
  simpa only [rank_of_det_ne_zero h] using T.rank_submatrix_le e e

theorem map_rank [DecidableEq ι] (f : K →+* L) (T : Matrix ι ι K) (ht : Tᵀ = T) :
    (f.mapMatrix T).rank = T.rank := by
  have hm : (f.mapMatrix T)ᵀ = f.mapMatrix T := congrArg f.mapMatrix ht
  apply le_antisymm
  · obtain ⟨P,hp,hd⟩ := principal _ hm
    let e := (Subtype.val : ↥P → ι)
    change (f.mapMatrix (T.submatrix e e)).det ≠ 0 at hd
    rw [← RingHom.map_det, map_ne_zero_iff f f.injective] at hd
    simpa only [Fintype.card_coe,hp] using minor_le T e hd
  · obtain ⟨P,hp,hd⟩ := principal T ht
    let e := (Subtype.val : ↥P → ι)
    have h : ((f.mapMatrix T).submatrix e e).det ≠ 0 := by
      change (f.mapMatrix (T.submatrix e e)).det ≠ 0
      rwa [← RingHom.map_det, map_ne_zero_iff f f.injective]
    simpa only [Fintype.card_coe,hp] using minor_le _ e h

/-- A symmetric matrix of rank at most two is a pullback of a binary form.
The padding works also for rank zero and the empty index set. -/
theorem plane (T : Matrix ι ι K) (ht : Tᵀ = T) (hr : T.rank ≤ 2) :
    ∃ (X : Matrix ι (Fin 2) K) (H : Matrix (Fin 2) (Fin 2) K),
      Hᵀ = H ∧ T = X * H * Xᵀ := by
  classical
  obtain ⟨P,hp,_,hs⟩ := rowBasis T
  let e := (Subtype.val : ↥P → ι)
  have h (i : ι) : T.row i ∈ span K (range (T.row ∘ e)) :=
    hs.symm ▸ (subset_span (mem_range_self i) : T.row i ∈ span K (range T.row))
  choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (h i)
  let X := Matrix.of x
  have hx' (i j : ι) : ∑ k, X i k * T (e k) j = T i j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,X,of_apply,Matrix.row_apply] using
      congrFun (hx i) j
  let U := T.submatrix e e
  have hu : Uᵀ = U := by rw [show U = T.submatrix e e from rfl, transpose_submatrix, ht]
  have he : X * U * Xᵀ = T := by
    ext i j
    have hsym (a b : ι) : T a b = T b a := congrArg (fun M => M b a) ht
    have hu' (k : ↥P) : (X * U) i k = T (e k) i := (hx' i (e k)).trans (hsym i (e k))
    rw [Matrix.mul_apply, hsym i j]
    simp_rw [hu', transpose_apply, mul_comm (T _ i)]
    exact hx' j i
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥P ≤ Fintype.card (Fin 2) by simpa [hp] using hr)
  let E : Matrix ↥P (Fin 2) K := Matrix.of fun i j => if a i = j then 1 else 0
  have hE : E * Eᵀ = 1 := by
    ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  refine ⟨X * E, Eᵀ * U * E, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hu, Matrix.mul_assoc]
  · rw [transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc X E Eᵀ,
      hE, Matrix.mul_one, Matrix.mul_assoc _ E Eᵀ, hE, Matrix.mul_one, he]

end AlgebraicLifting.CharTwo.Transfer
