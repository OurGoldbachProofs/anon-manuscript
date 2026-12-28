import NoetherCalogeroMoserAndBrauerObstructions.NcmLax

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix Finset
variable {ι R : Type*} [Fintype ι] [CommRing R]

theorem pair_cancellation (f : ι → ι → R) (hf : ∀ i j, f j i = -f i j)
    (hd : ∀ i, f i i = 0) : ∑ i, ∑ j, f i j = 0 := by
  classical
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_involution (fun p _ => Prod.swap p)
  · intro p _
    change f p.1 p.2 + f p.2 p.1 = 0
    rw [hf p.1 p.2, add_neg_cancel]
  · rintro ⟨i,j⟩ _ hn he
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    exact hn (he.2 ▸ hd _)
  · intro p _
    exact mem_univ _
  · intro p _
    exact Prod.swap_swap _

theorem skew_zero_diagonal_form (A : Matrix ι ι R) (ha : Aᵀ = -A)
    (hd : ∀ i, A i i = 0) (v : ι → R) : v ⬝ᵥ (A *ᵥ v) = 0 := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply pair_cancellation
  · intro i j
    have hh : A j i = -A i j := congrArg (fun M => M i j) ha
    rw [hh, neg_mul, mul_neg, mul_left_comm, mul_comm _ (v i), mul_left_comm (v i)]
  · intro i
    rw [hd, zero_mul, mul_zero]

end NoetherCalogeroMoserAndBrauerObstructions
