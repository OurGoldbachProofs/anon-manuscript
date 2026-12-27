import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCriticalScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Multi
variable {K : Type*} [Field K] [CharZero K] {x y z T R : K}

theorem nz (h : Branch x) : x ≠ 0 := by
  rcases h with rfl|rfl|rfl|rfl <;> norm_num

theorem denom (a : Branch x) (b : Branch y) (c : Branch z) : x*y*z+1 ≠ 0 := by
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;>
    rcases c with rfl|rfl|rfl|rfl <;> norm_num

theorem two (a : Branch x) (b : Branch y) (u : T*x*y+1=0) (e : T+x+y-3=0) : False := by
  have v : (x+y-3)*x*y=1 := by linear_combination x*y*e-u
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;> norm_num at v

theorem one (s : R=0 → Safe T) (c : Branch z)
    (e : T*(x*y*z+1)+x+y+z-3=0) (d : R*(x*y*z+1)=0)
    (a : T*y*z+1=0) (b : T*x*z+1=0) : False := by
  have eq : x=y := by linear_combination x*a-y*b
  subst y
  have nr : R=0 := by
    apply (mul_eq_zero.mp d).resolve_right
    intro h
    have v : 2*x+z-3=0 := by linear_combination e-T*h
    have k : z*(z-3)^2+4=0 := by linear_combination 4*h+z*(z-3-2*x)*v
    rcases c with rfl|rfl|rfl|rfl <;> norm_num at k
  apply ((s nr).2 z c).1
  linear_combination T*z*(e-x*a)-b

theorem free (s : R=0 → Safe T)
    (e : T*(x*y*z+1)+x+y+z-3=0) (d : R*(x*y*z+1)=0)
    (a : T*y*z+1=0) (b : T*x*z+1=0) (c : T*x*y+1=0) : False := by
  have eq : x=y := by linear_combination x*a-y*b
  have eq' : x=z := by linear_combination x*a-z*c
  subst y z
  have nr : R=0 := by
    apply (mul_eq_zero.mp d).resolve_right
    intro h
    have v : x=1 := by linear_combination (e-T*h)/3
    norm_num [v] at h
  apply (s nr).1
  linear_combination T*(T-3-2*x)*(e-x*a)+4*a

theorem finite (s : R=0 → Safe T)
    (e : T*(x*y*z+1)+x+y+z-3=0) (d : R*(x*y*z+1)=0)
    (a : Branch x ∨ T*y*z+1=0) (b : Branch y ∨ T*x*z+1=0)
    (c : Branch z ∨ T*x*y+1=0) : False := by
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · exact ((s ((mul_eq_zero.mp d).resolve_right (denom a b c))).2 x a).2 y z b c e
  · exact two a b c (by linear_combination e-z*c)
  · exact two a c b (by linear_combination e-y*b)
  · exact one s a (x:=y) (y:=z) (by linear_combination e) (by linear_combination d)
      (by linear_combination b) (by linear_combination c)
  · exact two b c a (by linear_combination e-x*a)
  · exact one s b (x:=x) (y:=z) (by linear_combination e) (by linear_combination d)
      (by linear_combination a) c
  · exact one s c e d a b
  · exact free s e d a b c

theorem single (e : T*y*z+1=0) (a : T+y+z-3=0)
    (b : Branch y ∨ T*z=0) (c : Branch z ∨ T*y=0) : False := by
  apply two _ _ e a
  · exact b.resolve_right fun h => one_ne_zero (by linear_combination e-y*h : (1:K)=0)
  · exact c.resolve_right fun h => one_ne_zero (by linear_combination e-z*h : (1:K)=0)

theorem infinite (e : x*y*z+1=0)
    (a : Branch x ∨ y*z=0) (b : Branch y ∨ x*z=0) (c : Branch z ∨ x*y=0) : False := by
  apply denom _ _ _ e
  · exact a.resolve_right fun h => one_ne_zero (by linear_combination e-x*h : (1:K)=0)
  · exact b.resolve_right fun h => one_ne_zero (by linear_combination e-y*h : (1:K)=0)
  · exact c.resolve_right fun h => one_ne_zero (by linear_combination e-z*h : (1:K)=0)

end Multi

end OddOrderTranscendentalBrauerAndEnriquesTowers
