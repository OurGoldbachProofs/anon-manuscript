import Char2Symplectic.Determinants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Polynomial Matrix
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def effective (A : Matrix I I K) (v l : I → K) :=
  A.charmatrix + (X : K[X]) ^ Fintype.card I • vecMulVec (C ∘ v) (C ∘ l)

def response (A : Matrix I I K) (v l : I → K) :=
  (C ∘ l) ⬝ᵥ A.charmatrix.adjugate *ᵥ (C ∘ v)

theorem effectiveDet (A : Matrix I I K) (v l : I → K) :
    (effective A v l).det = A.charpoly + X ^ Fintype.card I * response A v l := by
  rw [effective,detOuter,dotProduct_mulVec,← adjugate_transpose,vecMul_transpose]
  rw [dotProduct_comm]
  rfl

theorem adjugateVector (A : Matrix I I K) (hc : A.charpoly = X ^ Fintype.card I)
    (v : I → K) :
    A.charmatrix.adjugate *ᵥ (C ∘ v) =
      ∑ i ∈ Finset.range (Fintype.card I),
        (X : K[X])^(Fintype.card I - 1 - i) • (C ∘ (A^i *ᵥ v)) := by
  let n := Fintype.card I
  let f := fun i : ℕ => (X : K[X])^(n-i) • (C ∘ (A^i *ᵥ v))
  let g := fun i : ℕ => (X : K[X])^(n-1-i) • (C ∘ (A^i *ᵥ v))
  have ha : A^n = 0 := by
    have hn := A.aeval_self_charpoly
    rwa [hc,aeval_X_pow] at hn
  have step (i : ℕ) (hi : i ∈ Finset.range n) :
      A.charmatrix *ᵥ g i = f i - f (i+1) := by
    have lt := Finset.mem_range.mp hi
    have ce : A.charmatrix = diagonal (fun _ => X) - C.mapMatrix A := rfl
    unfold f g
    rw [ce, mulVec_smul,sub_mulVec,smul_sub,pow_succ',← mulVec_mulVec]
    funext j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,Function.comp_apply,
      C.map_mulVec]
    rw [← mul_assoc,← pow_succ,show n-1-i+1=n-i by omega,show n-(i+1)=n-1-i by omega]
    rfl
  have main : A.charmatrix *ᵥ (∑ i ∈ Finset.range n, g i) =
      (X : K[X])^n • (C ∘ v) := by
    rw [mulVec_sum,Finset.sum_congr rfl step,Finset.sum_range_sub']
    simp [f,ha,Function.comp_def]
    rfl
  have eq := congrArg (fun x => A.charmatrix.adjugate *ᵥ x) main
  have hdet : A.charmatrix.det = X^n := hc
  simp only [mulVec_mulVec,adjugate_mul,hdet,smul_mulVec,one_mulVec,mulVec_smul] at eq
  funext i
  exact mul_left_cancel₀ (pow_ne_zero n X_ne_zero) (congrFun eq.symm i)

theorem responseSeries (A : Matrix I I K) (hc : A.charpoly = X ^ Fintype.card I)
    (v l : I → K) :
    response A v l = ∑ i ∈ Finset.range (Fintype.card I),
      C (l ⬝ᵥ (A^i *ᵥ v)) * X^(Fintype.card I - 1 - i) := by
  rw [response,adjugateVector A hc,dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.map_dotProduct,dotProduct_smul,smul_eq_mul,mul_comm]

theorem responseCoeff (A : Matrix I I K) (hc : A.charpoly = X ^ Fintype.card I)
    (v l : I → K) (i : ℕ) (hi : i < Fintype.card I) :
    (response A v l).coeff (Fintype.card I-1-i) = l ⬝ᵥ (A^i *ᵥ v) := by
  rw [responseSeries A hc,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j hj hji
  have := Finset.mem_range.mp hj
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem effectiveZero [CharP K 2] [Nonempty I] (A : Matrix I I K) (v l : I → K) :
    (effective A v l).det = 0 ↔
      A.charpoly = X ^ Fintype.card I ∧
      ∀ i < Fintype.card I, l ⬝ᵥ (A^i *ᵥ v) = if i+1 = Fintype.card I then 1 else 0 := by
  rw [effectiveDet,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  constructor
  · intro he
    have hn : response A v l ≠ 0 := fun h =>
      A.charpoly_monic.ne_zero (by rw [he,h,mul_zero])
    have hd := A.charpoly_natDegree_eq_dim
    rw [he,natDegree_X_pow_mul _ hn] at hd
    have ec := eq_C_of_natDegree_eq_zero (show (response A v l).natDegree = 0 by omega)
    have e := A.charpoly_monic.coeff_natDegree
    rw [A.charpoly_natDegree_eq_dim,he,ec,mul_comm,coeff_C_mul_X_pow,ite_eq_left rfl] at e
    have hr : response A v l = 1 := ec.trans (by rw [e,map_one])
    have hc : A.charpoly = X^Fintype.card I := by rw [he,hr,mul_one]
    refine ⟨hc,fun i hi => ?_⟩
    rw [← responseCoeff A hc v l i hi,hr,coeff_one]
    split_ifs <;> first | rfl | omega
  rintro ⟨hc,h⟩
  rw [responseSeries A hc]
  have hn := Fintype.card_pos (α := I)
  rw [Finset.sum_eq_single_of_mem (Fintype.card I - 1) (Finset.mem_range.mpr (by omega))]
  · rw [h _ (by omega),ite_eq_left (by omega),Nat.sub_self,pow_zero,map_one,hc,mul_one,mul_one]
  intro j hj hne
  rw [h _ (Finset.mem_range.mp hj),ite_eq_right (by omega),map_zero,zero_mul]

end Char2Symplectic.Network
