import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.FourthRoot

variable {R : Type} [Ring R]

/-- The quarter of F²+3 is integral on a lattice on which F is trivial modulo two. -/
def quarter (d : R) := 1 + d + d*d

lemma clear (d : R) :
    4 * quarter d = (1 + 2*d)*(1 + 2*d) + 3 := by
  unfold quarter
  rw [show (3:R)=1+1+1 by norm_num, show (4:R)=1+1+1+1 by norm_num]
  noncomm_ring

lemma trace (f v : R) (norm : f*v = 5) (norm' : v*f = 5)
    (branch : f+v = 2 ∨ f+v = -2) : f*f + v*v = -6 := by
  have h : (f+v)*(f+v) = 4 := by
    rcases branch with e|e <;> rw [e] <;> norm_num
  calc
    _ = (f+v)*(f+v) - f*v - v*f := by noncomm_ring
    _ = _ := by rw [h,norm,norm']; norm_num

lemma product (f v : R) (norm : f*v = 5) (sum : f*f + v*v = -6) :
    (f*f + 3) * (v*v + 3) = 16 := by
  calc
    _ = f*(f*v)*v + 3*(f*f+v*v) + 9 := by rw [show (9:R)=3*3 by norm_num]; noncomm_ring
    _ = 5*5 + 3*(-6) + 9 := by
      rw [norm,sum, show f*5*v = 5*(f*v) by noncomm_ring, norm]
    _ = _ := by norm_num

variable [StarRing R]

lemma skew (inj : Function.Injective (fun x : R => 4*x)) (a f : R)
    (eq : 4*a = f*f + 3) (sum : f*f + star f * star f = -6) :
    star a = -a := by
  apply inj
  change 4 * star a = 4 * -a
  calc
    _ = star (4*a) := by
      rw [show (4:R)=1+1+1+1 by norm_num]
      simp only [add_mul,one_mul,star_add]
    _ = star f * star f + 3 := by rw [eq]; simp
    _ = - (f*f + 3) := by
      have h := congrArg (fun y : R => y - f*f + 3) sum
      rw [add_sub_cancel_left] at h
      rw [h, show (6:R)=3+3 by norm_num]
      noncomm_ring
    _ = _ := by rw [← eq,mul_neg]

theorem polarised (inj : Function.Injective (fun x : R => 4*x)) (a f : R)
    (eq : 4*a = f*f + 3) (norm : f * star f = 5)
    (sum : f*f + star f * star f = -6) :
    a*a = -1 ∧ star a * a = 1 ∧ a * star a = 1 := by
  have sk := skew inj a f eq sum
  have h : star f * star f + 3 = -(4*a) := by
    rw [eq]
    have e := congrArg (fun y : R => y - f*f + 3) sum
    rw [add_sub_cancel_left] at e
    rw [e, show (6:R)=3+3 by norm_num]
    noncomm_ring
  have u : a * (-a) = 1 := by
    apply inj
    apply inj
    change 4 * (4 * (a * -a)) = 4 * (4 * (1 : R))
    calc
      _ = (4*a) * -(4*a) := by noncomm_ring
      _ = 16 := by rw [← h,eq]; exact product _ _ norm sum
      _ = _ := by norm_num
  rw [sk, neg_mul, ← mul_neg,u]
  exact ⟨neg_eq_iff_eq_neg.mp ((mul_neg a a).symm.trans u),rfl,rfl⟩

end SelmerDescent.FourthRoot
