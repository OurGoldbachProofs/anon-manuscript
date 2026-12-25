import Char2Symplectic.EvenMaxRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Cubic
open Matrix Polynomial
variable {F I : Type} [Field F] [CharP F 2] [Fintype I]

theorem square (B : Matrix I I F) (hb : Bᵀ = B) (d u : I → F) (hd : ∀ i, d i ^ 2 = B i i) :
    u ⬝ᵥ B *ᵥ u = (d ⬝ᵥ u)^2 := by
  classical
  simp only [dotProduct,mulVec,Finset.mul_sum,CharTwo.sum_sq]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have he (i : I) :
      (∑ j, u i * (B i j * u j)) - (d i * u i)^2 =
      ∑ j, if i = j then 0 else u i * (B i j * u j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => if i = j then 0 else u i * (B i j * u j))
        (Finset.mem_univ i),ite_eq_left rfl,zero_add,mul_pow,hd]
    rw [show u i * (B i i * u i) = B i i * u i ^ 2 by ring,add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1.symm).symm
  simp_rw [he]
  apply cancelPairs
  · intro i j
    have hij : B j i = B i j := congrArg (fun T => T i j) hb
    by_cases e : i = j
    · subst j; rfl
    rw [ite_eq_right e,ite_eq_right (Ne.symm e),hij]
    ring
  · intro i; simp

theorem residualRank (B : Matrix I I F) (hb : Bᵀ = B) (d : I → F) (hd : ∀ i, d i^2 = B i i) :
    (B - vecMulVec d d).rank ≤ B.rank := by
  have hk : LinearMap.ker B.mulVecLin ≤ LinearMap.ker (B - vecMulVec d d).mulVecLin := by
    intro u hu
    change B *ᵥ u = 0 at hu
    change (B - vecMulVec d d) *ᵥ u = 0
    have he : d ⬝ᵥ u = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      rw [← square B hb _ _ hd,hu,dotProduct_zero]
    rw [sub_mulVec,hu,vecMulVec_mulVec,he]
    simp
  have h := Submodule.finrank_mono hk
  have h₁ := B.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := (B - vecMulVec d d).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

theorem noTriple (M : Matrix (Fin 3) (Fin 3) F) (hs : ∀ i j, M j i = M i j)
    (hz : ∀ i, M i i = 0) : M.det = 0 := by
  rw [det_fin_three,hz,hz,hz,hs 0 2,hs 0 1,hs 1 2]
  simp [mul_comm,mul_left_comm,CharTwo.add_self_eq_zero]

variable [DecidableEq I] [Fintype F]

def piece (B : Matrix I I F) : Matrix I I F :=
  vecMulVec (fun i => Even.root (B i i)) (fun i => Even.root (B i i))

theorem ranks (B : Matrix I I F) (hb : Bᵀ = B) (hr : B.rank ≤ 3) :
    (B - piece B).rank ≤ 2 ∧ (piece B).rank ≤ 1 := by
  refine ⟨?_,rank_vecMulVec_le _ _⟩
  let M := B - piece B
  have hs : Mᵀ = M := by simp [M,piece,transpose_vecMulVec,hb]
  have hz (i : I) : M i i = 0 := by
    simp [M,piece,vecMulVec,← sq,Even.root_sq]
  have hm : M.rank ≤ 3 := (residualRank B hb _ (fun i => Even.root_sq (B i i))).trans hr
  change M.rank ≤ 2
  by_contra! hg
  obtain ⟨P,hp,he⟩ := Transfer.principal M hs
  let e := (Fintype.equivFinOfCardEq (α := ↥P) (n := 3) (by rw [Fintype.card_coe]; omega)).symm
  apply he
  rw [← det_submatrix_equiv_self e]
  apply noTriple
  · intro i j
    exact congrArg (fun T => T (e i).val (e j).val) hs
  exact fun i => hz _

theorem merge (A B : Matrix I I F) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hr : B.rank < Fintype.card F) (s t : F)
    (h : (A + s • (B - piece B) + t • piece B).det ≠ 0) :
    ∃ u : F, (A + u • B).det ≠ 0 := by
  by_contra! hn
  have hp : (line A B).det = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := F))
    · intro u
      change evalRingHom u _ = _
      rw [RingHom.map_det,evalLine,hn]
    exact lt_of_le_of_lt (lineDegree A B) hr
  let d := fun i => Even.root (B i i)
  have he := evenLift A B d ha hb (fun i => Even.root_sq _) (C (t-s))
  rw [hp,map_zero,mul_zero,add_zero] at he
  have hh := congrArg (evalRingHom s) he
  rw [RingHom.map_det,map_add,evalLine,map_zero] at hh
  have hx : (evalRingHom s).mapMatrix (C (t-s) • vecMulVec (C ∘ d) (C ∘ d)) =
      (t-s) • piece B := by ext i j; simp [piece,d,vecMulVec]
  rw [hx,sub_smul] at hh
  apply h
  rw [smul_sub]
  rw [show A + (s • B - s • piece B) + t • piece B =
    A + s • B + (t • piece B - s • piece B) by abel,hh]

end Char2Symplectic.Cubic
