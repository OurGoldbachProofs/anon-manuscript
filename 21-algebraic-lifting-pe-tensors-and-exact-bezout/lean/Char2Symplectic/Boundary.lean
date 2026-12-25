import Char2Symplectic.EvenLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Boundary
open Matrix Polynomial
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]

omit [CharP K 2] in
theorem diagonalLine (a : ι → K) :
    (line (diagonal a) 1).det = ∏ i, (X + C (a i)) := by
  have h : line (diagonal a) 1 = diagonal fun i => X + C (a i) := by
    ext i j
    by_cases he : i = j
    · subst j; simp [line,add_comm]
    simp [line,he]
  rw [h,det_diagonal]

def curved (a : ι → K) (q : ℕ) : Matrix ι ι K[X] :=
  line (diagonal a) 1 + ((X : K[X])^q + X) • vecMulVec (fun _ => 1) (fun _ => 1)

theorem curvedFormula (a : ι → K) (q : ℕ) :
    (curved a q).det = (∏ i, (X + C (a i))) + (X^q + X) * derivative (∏ i, (X + C (a i))) := by
  have h := evenLift (diagonal a) 1 (fun _ => 1) (by simp) (by simp) (by simp) (X^q + X)
  rw [diagonalLine] at h
  simpa [curved,Function.comp_def] using h

theorem noPoint (a : ι → K) (h : Function.Surjective a) (x : K) :
    (diagonal a + x • (1 : Matrix ι ι K)).det = 0 := by
  obtain ⟨i,hi⟩ := h x
  rw [← evalLine, ← RingHom.map_det,diagonalLine,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,CharTwo.add_self_eq_zero])

variable [DecidableEq K] [Fintype K]
theorem gridProduct : (∏ a : K, (X + C a)) = X ^ Fintype.card K + X := by
  let p := line (diagonal (id : K → K)) 1
  have h : p.det = C (p.det.coeff (Fintype.card K)) * (X ^ Fintype.card K - X) :=
    gridZero (RingHom.id K) p.det ((lineDegree _ _).trans (rank_le_card_width _)) fun a => by
      change evalRingHom a _ = _
      unfold p
      rw [RingHom.map_det,evalLine,noPoint id Function.surjective_id]
  have he : p.det.coeff (Fintype.card K) = 1 := by
    unfold p line
    rw [add_comm]
    exact (coeff_det_X_add_C_card 1 _).trans det_one
  rw [he,map_one,one_mul,CharTwo.sub_eq_add] at h
  exact (diagonalLine id).symm.trans h

theorem critical : (curved (id : K → K) (Fintype.card K)).det = 0 := by
  rw [curvedFormula]
  simp only [id_eq,gridProduct,map_add,derivative_X_pow,FiniteField.cast_card_eq_zero,
    map_zero,zero_mul,derivative_X,zero_add,mul_one,CharTwo.add_self_eq_zero]

def extra (K : Type) [Field K] : K ⊕ Bool → K := Sum.elim id (fun b => if b then 1 else 0)

theorem beyond :
    (∀ x : K, (diagonal (extra K) + x • (1 : Matrix (K ⊕ Bool) (K ⊕ Bool) K)).det = 0) ∧
    (curved (extra K) (Fintype.card K)).det = (X^Fintype.card K + X)^2 ∧
    (curved (extra K) (Fintype.card K)).det ≠ 0 := by
  refine ⟨noPoint _ (fun x => ⟨Sum.inl x,rfl⟩),?_⟩
  have h : (curved (extra K) (Fintype.card K)).det = (X^Fintype.card K + X)^2 := by
    rw [curvedFormula, Fintype.prod_sum_type]
    simp only [extra,Sum.elim_inl,Sum.elim_inr,id_eq,gridProduct,Fintype.prod_bool,
      Bool.false_eq_true,↓reduceIte,map_one,map_zero,add_zero,derivative_mul,map_add,
      derivative_X_pow,FiniteField.cast_card_eq_zero,zero_mul,derivative_X,derivative_one]
    grind
  refine ⟨h,?_⟩
  rw [h,← CharTwo.sub_eq_add]
  exact pow_ne_zero _ (X_pow_sub_X_ne_zero Fintype.one_lt_card)

end Char2Symplectic.Boundary
