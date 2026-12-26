import Char2Symplectic.Petals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network

variable {K : Type*} [Field K]

/-- On the symplectic quotient the change of one moving site lies in
a fixed line. The two distinct quadratic denominators cannot occur
when the constant term is transverse. -/
theorem transverse (f g x y c d : K) (nx : x ≠ 0) (ng : g ≠ 0)
    (coeff : f*y = g*x) (const : f*y*c = g*x*d) :
    c = d := by
  rw [coeff] at const
  exact mul_left_cancel₀ (mul_ne_zero ng nx) const

/-- Coefficient of the cubic contraction under translation. The
first relation compares the two variations of the projected column. -/
theorem cubicBalance [CharP K 2] (p r q s a b e k x : K)
    (pe : p ≠ 0) (se : s ≠ 0) (xe : x ≠ 0) (ee : e ≠ 0)
    (sym : b*p = a*s)
    (coeff : e*b*p*x*(p*q+r*s)+e^4*k^2*x^2*p*s = 0) :
    e^3*k^2*x = a*q+b*r := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero ee pe) se) xe)
  have eq : e*b*p*x*(p*q+r*s) = e^4*k^2*x^2*p*s :=
    add_right_cancel (coeff.trans (CharTwo.add_self_eq_zero _).symm)
  calc
    _ = e^4*k^2*x^2*p*s := by ring
    _ = e*b*p*x*(p*q+r*s) := eq.symm
    _ = e*p*s*x*(a*q+b*r) := by
      linear_combination e*p*x*q*sym

/-- Evaluating the two flat-path sums at infinity leaves just
the two direct edges, twice. -/
theorem flatLimit [CharP K 2] (a b e k x : K)
    (ne : e ≠ 0) (nk : k ≠ 0) (nx : x ≠ 0)
    (direct : e^3*k^2*x = a*b+b*a) : False := by
  rw [mul_comm b a,CharTwo.add_self_eq_zero] at direct
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ne) (pow_ne_zero 2 nk)) nx direct

/-- When every path preserves the same plane, the first three
moments of the adjugate cannot simultaneously vanish. Inputs
(a,b) and (c,d) are given in the basis consisting of the root and
its companion. Terms on higher antidiagonals are unrestricted. -/
theorem planeMoments (a b c d r s t i j k l : K)
    (left : a ≠ 0 ∨ b ≠ 0) (right : c ≠ 0 ∨ d ≠ 0)
    (nr : r ≠ 0) (ns : s ≠ 0) (nt : t ≠ 0)
    (one : b*d*r = 0) (two : a*d*s+b*c*t+b*d*i = 0)
    (three : a*c+a*d*j+b*c*k+b*d*l = 0) : False := by
  rcases mul_eq_zero.mp ((mul_eq_zero.mp one).resolve_right nr) with hb|hd
  · have na := left.resolve_right (not_not.mpr hb)
    have hd : d = 0 := by
      by_contra nd
      simp [hb,na,nd,ns] at two
    have nc := right.resolve_right (not_not.mpr hd)
    simp [hb,hd,na,nc] at three
  have nc := right.resolve_right (not_not.mpr hd)
  have hb : b = 0 := by
    by_contra nb
    simp [hd,nb,nc,nt] at two
  have na := left.resolve_right (not_not.mpr hb)
  simp [hb,hd,na,nc] at three

/-- A directed feedback pair whose vertices are present together
on each cycle is a singleton feedback set at either end. -/
theorem bothCuts {V : Type*} (cycles : Set (Set V)) (a b : V)
    (cut : ∀ c ∈ cycles, a ∈ c ∨ b ∈ c)
    (linked : ∀ c ∈ cycles, a ∈ c ↔ b ∈ c) :
    ∀ c ∈ cycles, a ∈ c ∧ b ∈ c := by
  intro c hc
  exact (cut c hc).elim (fun h => ⟨h,(linked c hc).mp h⟩)
    (fun h => ⟨(linked c hc).mpr h,h⟩)

end Char2Symplectic.Network
