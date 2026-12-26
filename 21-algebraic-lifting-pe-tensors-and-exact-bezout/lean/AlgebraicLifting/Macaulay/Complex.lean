import AlgebraicLifting.Macaulay.Boundary

/-! Cancellation of the two deletion orders, without any characteristic restriction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]

variable {b : Bool} {f : Fin n → Form n R}

def twice (f : Fin n → Form n R) (p q : Flag d b) (i j : Fin n) : R :=
  ∑ r : Flag d (!b), boundaryStep f i p.val r.val * boundaryStep f j r.val q.val

theorem twice_eq (p q : Flag d b) (i j : Fin n) :
    twice f p q i j =
      if j ∈ q.val.2 ∧ i ∈ q.val.2.erase j ∧ p.val.2 = (q.val.2.erase j).erase i then
        (orientation (q.val.2.erase j) i * orientation q.val.2 j) *
          ∑ u : Rows d, entry f i p.val.1 u * entry f j u q.val.1 else 0 := by
  let g := fun r => boundaryStep f i p.val r * boundaryStep f j r q.val
  have hz : ∑ r : {u // ¬ allowed d (!b) u}, g r.val = 0 := by
    apply sum_eq_zero
    intro r _
    exact mul_eq_zero_of_right _ (by_contra fun h => r.property (step_support h))
  have ht : twice f p q i j = ∑ r, g r := by
    rw [← Fintype.sum_subtype_add_sum_subtype (allowed d (!b)),hz,add_zero]
    rfl
  rw [ht,Fintype.sum_prod_type]
  have hs (u : Rows d) :
      ∑ a, g (u,a) = g (u,q.val.2.erase j) := by
    apply Fintype.sum_eq_single
    intro a ha
    simp [g,boundaryStep,ha]
  simp_rw [hs]
  unfold g boundaryStep
  dsimp only
  by_cases hj : j ∈ q.val.2
  · simp only [hj,and_true,true_and,↓reduceIte]
    split_ifs
    · rw [Finset.mul_sum]
      apply sum_congr rfl
      intro u _
      ring
    simp
  simp [hj]

theorem twice_swap (hf : ∀ i, (f i).IsHomogeneous (d i)) (p q : Flag d b)
    {i j : Fin n} (h : i < j) :
    twice f p q i j + twice f p q j i = 0 := by
  rw [twice_eq,twice_eq,erase_right_comm]
  simp only [mem_erase,ne_eq,h.ne,h.ne',not_false_eq_true,true_and]
  split_ifs with h₁ h₂ h₃
  · have hi := q.property.1 h₁.2.1
    have hj := q.property.1 h₁.1
    rw [sign_erase _ _ _ h₁.2.1 h,convolution hf h.ne _ _ hi hj,
      convolution hf h.ne' _ _ hj hi,mul_comm (f j),tsub_right_comm,neg_mul,add_neg_cancel]
  · exact False.elim (h₂ ⟨h₁.2.1,h₁.1,h₁.2.2⟩)
  · exact False.elim (h₁ ⟨h₃.2.1,h₃.1,h₃.2.2⟩)
  · exact add_zero 0

theorem square_zero (hf : ∀ i, (f i).IsHomogeneous (d i)) (b : Bool) :
    differential d b (!b) f * differential d (!b) b f = 0 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [differential,of_apply,Finset.sum_mul, Matrix.zero_apply]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ i, (∑ u : Flag d (!b), ∑ j, boundaryStep f i p.val u.val *
      boundaryStep f j u.val q.val) = ∑ j, twice f p q i j from fun _ => sum_comm]
  rw [← Fintype.sum_prod_type' (twice f p q)]
  apply sum_involution (fun a _ => (a.2,a.1))
  · rintro ⟨i,j⟩ _
    rcases lt_trichotomy i j with h|rfl|h
    · exact twice_swap hf p q h
    · simp [twice_eq]
    rw [add_comm]
    exact twice_swap hf p q h
  · rintro ⟨i,j⟩ _ hn he
    obtain rfl : i = j := (congrArg Prod.fst he).symm
    simp [twice_eq] at hn
  · exact fun _ _ => mem_univ _
  exact fun _ _ => rfl

end AlgebraicLifting.Macaulay
