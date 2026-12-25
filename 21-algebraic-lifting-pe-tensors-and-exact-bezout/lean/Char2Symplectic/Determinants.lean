import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic
open Matrix Polynomial
variable {ι R K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field K]

def mixed (A B : Matrix ι ι R) (s : Finset ι) : Matrix ι ι R :=
  Matrix.of (s.piecewise B A)

theorem detExpand (A B : Matrix ι ι R) (t : R) :
    (A + t • B).det = ∑ s : Finset ι, t ^ s.card * (mixed A B s).det := by
  let f := (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap
  rw [add_comm]
  change f ((fun i => t • B i) + fun i => A i) = _
  rw [f.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : s.piecewise (fun i => t • B i) A =
      s.piecewise (fun i => t • mixed A B s i) (mixed A B s) := by
    ext i j
    by_cases h : i ∈ s <;> simp [Finset.piecewise, mixed,h]
  rw [e]
  refine (f.map_piecewise_smul (fun _ => t) (mixed A B s) s).trans ?_
  simp only [RingHom.id_apply, Finset.prod_const, smul_eq_mul]
  rfl

theorem mixedRank {A B : Matrix ι ι K} {s : Finset ι}
    (h : (mixed A B s).det ≠ 0) : s.card ≤ B.rank := by
  let e := (Subtype.val : ↥s → ι)
  have hl := (linearIndependent_rows_of_det_ne_zero h).comp e Subtype.val_injective
  have hh : (mixed A B s).row ∘ e = (B.submatrix e id).row := by
    ext i j
    simp [mixed,e,Finset.piecewise,i.property]
  rw [hh] at hl
  simpa only [hl.rank_matrix,Fintype.card_coe] using B.rank_submatrix_le e id

def line (A B : Matrix ι ι R) : Matrix ι ι R[X] :=
  C.mapMatrix A + (X : R[X]) • C.mapMatrix B

theorem evalLine (A B : Matrix ι ι R) (t : R) :
    (evalRingHom t).mapMatrix (line A B) = A + t • B := by
  ext i j
  simp [line]
  exact mul_comm _ _

theorem lineDegree (A B : Matrix ι ι K) : (line A B).det.natDegree ≤ B.rank := by
  rw [line,detExpand]
  apply natDegree_sum_le_of_forall_le
  intro s _
  have h : mixed (C.mapMatrix A) (C.mapMatrix B) s = C.mapMatrix (mixed A B s) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [mixed,Finset.piecewise,hi]
  rw [h, ← RingHom.map_det]
  by_cases hz : (mixed A B s).det = 0
  · simp [hz]
  simpa using (natDegree_mul_le (p := X ^ s.card) (q := C (mixed A B s).det)).trans
    (by simpa using mixedRank hz : _ ≤ B.rank)

theorem detOuter (M : Matrix ι ι R) (u v : ι → R) (t : R) :
    (M + t • vecMulVec u v).det = M.det + t * (u ⬝ᵥ Mᵀ.adjugate *ᵥ v) := by
  let F (s : Finset ι) := t^s.card * (mixed M (vecMulVec u v) s).det
  rw [detExpand]
  have hz (s : Finset ι) (hs : 1 < s.card) : F s = 0 := by
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hs
    let N := mixed M (vecMulVec u v) s
    have h (l : ι) (hl : l ∈ s) : N l = u l • v := by
      funext a
      simp [N,mixed,Finset.piecewise,hl,vecMulVec]
    have hN : N.det = 0 := by
      conv_lhs => rw [← N.updateRow_eq_self i,h i hi,det_updateRow_smul]
      have h' : N.updateRow i v j = u j • v := by
        rw [← h j hj]; ext; simp [hij.symm]
      rw [← (N.updateRow i v).updateRow_eq_self j,h',det_updateRow_smul,
        det_zero_of_row_eq hij (by ext; simp [hij]),mul_zero,mul_zero]
    exact mul_eq_zero_of_right _ hN
  have h0 : F ∅ = M.det := by
    have hm : mixed M (vecMulVec u v) ∅ = M := by ext; simp [mixed,Finset.piecewise]
    simp [F,hm]
  have h1 (i : ι) : F {i} = t * (u i * (Mᵀ.adjugate *ᵥ v) i) := by
    have hm : mixed M (vecMulVec u v) {i} = M.updateRow i (u i • v) := by
      ext a b
      by_cases h : a = i
      · subst a; simp [mixed,vecMulVec,Finset.piecewise]
      simp [mixed,Finset.piecewise,updateRow_apply,h]
    simp only [F,hm,Finset.card_singleton,pow_one,det_updateRow_smul,
      ← cramer_eq_adjugate_mulVec,cramer_apply,updateCol_transpose,det_transpose]
  let G := fun i : ι => ({i} : Finset ι)
  have hi : Function.Injective G := fun i j he => by simpa [G] using he
  have he : ∑ s, F s = ∑ s ∈ insert ∅ (Finset.univ.image G), F s := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hs
    apply hz
    by_contra! hl
    rcases Nat.eq_zero_or_pos s.card with h|h
    · exact hs (by simp [Finset.card_eq_zero.mp h])
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hl h)
    exact hs (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  change ∑ s, F s = _
  rw [he, Finset.sum_insert (by simp [G]),h0,Finset.sum_image hi.injOn,dotProduct,Finset.mul_sum]
  exact congrArg (M.det + ·) (Finset.sum_congr rfl fun i _ => h1 i)

theorem derivativeDet (M : Matrix ι ι R[X]) :
    derivative M.det = ∑ j, ∑ i, M.adjugate j i * derivative (M i j) := by
  have hc (j : ι) : (M.updateCol j (fun i => derivative (M i j))).det =
      ∑ i, M.adjugate j i * derivative (M i j) := by
    rw [← cramer_apply,cramer_eq_adjugate_mulVec]; rfl
  simp_rw [← hc,det_apply',map_sum,derivative_mul,derivative_intCast,zero_mul,zero_add,
    derivative_prod_finset,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [updateCol_apply, ↓reduceIte]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]

end Char2Symplectic
