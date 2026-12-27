import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Pfaffian
open Matrix Equiv
noncomputable section

variable {K : Type} [Field K] {n : ℕ}
abbrev Mat (d : ℕ) (k : Type) := Matrix (Fin d) (Fin d) k

def front (d : ℕ) : Fin 2 ⊕ Fin d ≃ Fin (d+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 d))

def blocks (A : Mat (n+2) K) (s : Perm (Fin (n+2))) :=
  A.submatrix ((front n).trans s) ((front n).trans s)

def nextBlock (A : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K) :=
  A.toBlocks₂₂ - A.toBlocks₂₁ * A.toBlocks₁₁⁻¹ * A.toBlocks₁₂

def available (A : Mat (n+2) K) (s : Perm (Fin (n+2))) :=
  (blocks A s).toBlocks₁₁ 0 1 ≠ 0

/- Signed two-row elimination in the standard orientation. -/
open Classical in
def pf : (d : ℕ) → Mat d K → K
  | 0, _ => 1
  | 1, _ => 0
  | d+2, A =>
    if h : ∃ s, available A s then
      let s := Classical.choose h
      let M := blocks A s
      ((Perm.sign s : ℤ) : K) * M.toBlocks₁₁ 0 1 * pf d (nextBlock M)
    else 0

lemma diag {I : Type} {A : Matrix I I K} (odd : (2:K) ≠ 0) (h : Aᵀ = -A)
    (i : I) : A i i = 0 := by
  have a : A i i = -A i i := congrArg (fun B => B i i) h
  apply (mul_eq_zero.mp (show 2 * A i i = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp a)).resolve_left odd

lemma no_pivot (A : Mat (n+2) K) (odd : (2:K) ≠ 0) (sk : Aᵀ = -A)
    (h : ¬ ∃ s, available A s) : A = 0 := by
  ext i j
  by_cases hij : i = j
  · subst j; exact diag odd sk i
  let a := front n (.inl 0)
  let b := front n (.inl 1)
  have ne : b ≠ a := fun e => by
    have u := (front n).injective e
    simp at u
  let p := swap a i
  have v : p a = i := swap_apply_left _ _
  have w : i ≠ p b := v ▸ fun e => ne (p.injective e.symm)
  let s := p.trans (swap (p b) j)
  have s₁ : s a = i := by simp only [s,trans_apply,v,swap_apply_of_ne_of_ne w hij]
  have s₂ : s b = j := swap_apply_left _ _
  by_contra g
  apply h
  refine ⟨s,?_⟩
  change A (s a) (s b) ≠ 0
  rwa [s₁,s₂]

lemma split (M : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) K)
    (odd : (2:K) ≠ 0) (h : Mᵀ = -M) (pivot : M.toBlocks₁₁ 0 1 ≠ 0) :
    M.det = (M.toBlocks₁₁ 0 1)^2 * (nextBlock M).det ∧
    (nextBlock M)ᵀ = -nextBlock M := by
  have a : M.toBlocks₁₁ᵀ = -M.toBlocks₁₁ := congrArg (fun B => B.toBlocks₁₁) h
  have b : M.toBlocks₁₂ᵀ = -M.toBlocks₂₁ := congrArg (fun B => B.toBlocks₂₁) h
  have c : M.toBlocks₂₁ᵀ = -M.toBlocks₁₂ := congrArg (fun B => B.toBlocks₁₂) h
  have d : M.toBlocks₂₂ᵀ = -M.toBlocks₂₂ := congrArg (fun B => B.toBlocks₂₂) h
  have det : M.toBlocks₁₁.det = (M.toBlocks₁₁ 0 1)^2 := by
    have z : M.toBlocks₁₁ 1 0 = -M.toBlocks₁₁ 0 1 := congrArg (fun B => B 0 1) a
    rw [det_fin_two,diag odd a,z]; ring
  have unit : IsUnit M.toBlocks₁₁.det := isUnit_iff_ne_zero.mpr (by rw [det]; exact pow_ne_zero _ pivot)
  let _ := invertibleOfIsUnitDet _ unit
  constructor
  · have e := det_fromBlocks₁₁ M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
    rw [fromBlocks_toBlocks,det,invOf_eq_nonsing_inv] at e
    exact e
  · have inv : M.toBlocks₁₁⁻¹ᵀ = -M.toBlocks₁₁⁻¹ := by
      rw [transpose_nonsing_inv,a]
      exact inv_eq_right_inv (by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,mul_nonsing_inv _ unit])
    rw [nextBlock,transpose_sub,transpose_mul,transpose_mul,d,b,c,inv,
      Matrix.neg_mul]
    simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
    abel

theorem pf_sq (odd : (2:K) ≠ 0) (d : ℕ) (A : Mat d K) (h : Aᵀ = -A) :
    pf d A ^ 2 = A.det := by
  classical
  match d with
  | 0 => rw [pf,det_fin_zero,one_pow]
  | 1 => rw [pf,det_fin_one,diag odd h]; simp
  | d+2 =>
    rw [pf]
    split_ifs with e
    · let s := Classical.choose e
      have sk : (blocks A s)ᵀ = -blocks A s := by
        rw [blocks,transpose_submatrix,h]; rfl
      have pivot : (blocks A s).toBlocks₁₁ 0 1 ≠ 0 := Classical.choose_spec e
      obtain ⟨eq,sk'⟩ := split (blocks A s) odd sk pivot
      have sign : (((Perm.sign s : ℤ) : K))^2 = 1 := by
        rcases Int.units_eq_one_or (Perm.sign s) with hx|hx <;> simp [hx]
      change (((Perm.sign s : ℤ) : K) * _ * pf d (nextBlock (blocks A s)))^2 = _
      rw [mul_pow,mul_pow,sign,one_mul,pf_sq odd d _ sk',← eq,blocks,det_submatrix_equiv_self]
    · rw [no_pivot A odd h e,det_zero]; simp

end
end Pfaffian

end EquivariantIwasawaTwists
