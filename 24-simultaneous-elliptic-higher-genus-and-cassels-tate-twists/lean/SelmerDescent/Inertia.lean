import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Inertia
variable {R : Type} [Ring R]

/-- Separation of the two idempotents arising from complex conjugation and a
Frobenius of square -7. The arguments are valid in a noncommutative ring. -/
lemma commute [CharP R 2] (a n : R) (ha : a*a=a) (hn : n*n=n)
    (hf : (a+n)*(a+n)=a+n) : a*n=n*a := by
  rw [add_mul,mul_add,mul_add,ha,hn,add_assoc,add_left_cancel_iff,
      ← add_assoc,add_eq_right] at hf
  exact (eq_neg_of_add_eq_zero_left hf).trans (CharTwo.neg_eq _)

/-- When inertia is already diagonal, the linearized tame relation kills
the leading error in the Frobenius block. -/
lemma off_diagonal (n d : R) (hd : d*n=n*d)
    (side : (n*d=d ∧ d*n=0) ∨ (n*d=0 ∧ d*n=d)) : d=0 := by
  rcases side with ⟨h,k⟩ | ⟨h,k⟩
  · exact h.symm.trans (hd.symm.trans k)
  · exact k.symm.trans (hd.trans h)

lemma derivative (a n z : R) (ha : a*z+z*a=z)
    (hf : (a+n)*z+z*(a+n)=z) : z*n = -(n*z) := by
  rw [add_mul,mul_add,add_add_add_comm,ha,add_eq_left] at hf
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm,hf])

theorem error_vanishes [CharP R 2] (a n z d : R)
    (hd : d*n=n*d)
    (ha : a*z+z*a=z) (hf : (a+n)*z+z*(a+n)=z)
    (sz : (n*z=z ∧ z*n=0) ∨ (n*z=0 ∧ z*n=z))
    (sd : (n*d=d ∧ d*n=0) ∨ (n*d=0 ∧ d*n=d)) :
    z=0 ∧ d=0 := by
  have e := derivative a n z ha hf
  rw [CharTwo.neg_eq] at e
  exact ⟨off_diagonal n z e sz,off_diagonal n d hd sd⟩

/-- The central lift in a two-adic ring gains one power of two at each step. -/
lemma square_error (x : R) :
    x*x*(x*x)-x*x = (x*x-x)*((x*x-x)+2*x) := by
  noncomm_ring

lemma improve (x y : R) (k : ℕ) (e : x*x-x=2^(k+1)*y) :
    ∃ z : R, x*x*(x*x)-x*x=2^(k+2)*z := by
  refine ⟨y*(2^k*y+x),?_⟩
  rw [square_error,e,pow_succ _ (k+1),pow_succ _ k]
  have a : (2:R)^k * 2 = 2 * (2:R)^k := (Commute.self_pow (2:R) k).symm
  rw [a]
  noncomm_ring

end SelmerDescent.Inertia
