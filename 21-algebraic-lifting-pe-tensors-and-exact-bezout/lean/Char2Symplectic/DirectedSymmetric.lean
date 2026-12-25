import Char2Symplectic.DirectedReverse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Matrix Finset

variable {K ι β : Type} [Field K] [CharP K 2]

theorem unsigned {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α K) :
    M.det = ∑ σ : Equiv.Perm α, ∏ p, M (σ p) p := by
  rw [Matrix.det_apply']
  refine sum_congr rfl ?_
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
    simp [h, CharTwo.neg_eq]

variable [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]

theorem sumContrib (A : Square ι β K) (ha : reciprocal A) :
    ∑ σ, contribution A σ = (Aᵀ+A).det := by
  rw [unsigned, ← sub_eq_zero, ← sum_sub_distrib]
  apply sum_involution (fun σ _ => σ⁻¹)
  · intro σ _
    have he : ∏ p, (Aᵀ+A) (σ⁻¹ p) p = ∏ p, (Aᵀ+A) (σ p) p := by
      symm
      refine Fintype.prod_equiv σ _ _ ?_
      intro p
      simp [add_comm]
    rw [he, reversed A ha, CharTwo.add_self_eq_zero]
  · intro σ _ hn he
    exact hn (sub_eq_zero.mpr (fixed A ha σ he))
  · intro σ _
    exact inv_inv σ
  · intros
    exact mem_univ _

def twisted (q : ℕ) (A N : Square ι β K) (t : ι → K) : Square ι β K :=
  Matrix.of fun p r => (t r.1)^q * N p r + (t r.1 * (Aᵀ + A) p r + A p r)

variable [Fintype K]

theorem transposeCoefficient {q : ℕ} (hk : q*q + q + 5 < Fintype.card K)
    (h : Fintype.card β = q) (hq : 0 < q) (A N : Square ι β K) (ha : reciprocal A) :
    ∑ t, (∏ i, weight q (t i)) * (twisted q A N t).det = (Aᵀ+A).det := by
  rw [← sumContrib A ha]
  simp only [unsigned, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro σ _
  let f (i : ι) (x : K) := weight q x *
    ∏ j : β, (x^q*N (σ (i,j)) (i,j) + (x*(Aᵀ+A) (σ (i,j)) (i,j) + A (σ (i,j)) (i,j)))
  have h₁ (t : ι → K) : (∏ i, weight q (t i)) * (∏ p, twisted q A N t (σ p) p) =
      ∏ i, f i (t i) := by
    rw [Fintype.prod_prod_type, ← prod_mul_distrib]
    rfl
  simp only [h₁]
  rw [← Fintype.prod_sum f]
  refine prod_congr rfl ?_
  intro i _
  have hb (j : β) : (Aᵀ+A) (σ (i,j)) (i,j) + A (σ (i,j)) (i,j) =
      Aᵀ (σ (i,j)) (i,j) := by simp [add_assoc, CharTwo.add_self_eq_zero]
  have hl := localMoment hk h hq (fun j => A (σ (i,j)) (i,j))
    (fun j => (Aᵀ+A) (σ (i,j)) (i,j)) (fun j => N (σ (i,j)) (i,j))
  simp only [hb] at hl
  exact hl

theorem transposeInvertible {q : ℕ} (hk : q*q + q + 5 < Fintype.card K)
    (h : Fintype.card β = q) (hq : 0 < q) (A N : Square ι β K) (ha : reciprocal A)
    (hu : (Aᵀ+A).det ≠ 0) :
    ∃ t, (twisted q A N t).det ≠ 0 := by
  by_contra! hz
  have he := transposeCoefficient hk h hq A N ha
  simp only [hz,mul_zero,sum_const_zero] at he
  exact hu he.symm

end Char2Symplectic.Network
