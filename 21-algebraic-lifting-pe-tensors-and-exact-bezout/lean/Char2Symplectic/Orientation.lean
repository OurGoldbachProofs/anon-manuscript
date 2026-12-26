import Char2Symplectic.TwoUpdates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
section
variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]

/-- Identify the two orientations without choosing a factorization
of the univariate characteristic polynomial. -/
theorem orientationFork (a b da db p g h l c u v x y : R)
    (hp : p ≠ 0)
    (z : a*b = c*p*g) (o : da*b+a*db = c*(h*g+p*l)) (t : da*db = c*h*l)
    (hx : x = da*(u*p+v*g)+a*(u*h+v*l))
    (hy : y = db*(u*p+v*g)+b*(u*h+v*l)) :
    (x*b = c*v*(p*l+h*g)*g ∧ y*a = c*u*(p*l+h*g)*p) ∨
    (y*a = c*v*(p*l+h*g)*g ∧ x*b = c*u*(p*l+h*g)*p) := by
  have zero : (da*p+a*h)*(db*p+b*h) = 0 := by
    calc
      _ = da*db*p^2+(da*b+a*db)*p*h+a*b*h^2 := by ring
      _ = 0 := by
        rw [z,o,t]
        ring_nf
        simp [CharTwo.two_eq_zero]
  have sum : x*b+y*a = c*v*(p*l+h*g)*g + c*u*(p*l+h*g)*p := by
    calc
      _ = (da*b+a*db)*(u*p+v*g)+2*(a*b)*(u*h+v*l) := by rw [hx,hy]; ring
      _ = _ := by rw [o,CharTwo.two_eq_zero]; ring
  have move (s r ds m : R) (hs : s*r = c*p*g) (hd : ds*p+s*h = 0)
      (hm : m = ds*(u*p+v*g)+s*(u*h+v*l)) :
      m*r = c*v*(p*l+h*g)*g := by
    apply mul_left_cancel₀ hp
    calc
      _ = (ds*p+s*h)*r*(u*p+v*g)+(s*r)*v*(p*l-h*g) := by rw [hm]; ring
      _ = _ := by rw [hd,hs,CharTwo.sub_eq_add]; ring
  rcases mul_eq_zero.mp zero with h₁ | h₂
  · have e := move a b da x z h₁ hx
    rw [e] at sum
    exact Or.inl ⟨e,add_left_cancel sum⟩
  have e := move b a db y ((mul_comm _ _).trans z) h₂ hy
  rw [e,add_comm (x*b)] at sum
  exact Or.inr ⟨e,add_left_cancel sum⟩

end

open Polynomial
variable {K : Type*} [Field K]

theorem productCap {a b c : K[X]} {j k l : ℕ}
    (ha : a.natDegree ≤ j) (hb : b.natDegree ≤ k) (hc : c.natDegree ≤ l) :
    (a*b*c).natDegree ≤ j+k+l :=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add ha hb)) hc)

/-- The two edges through the distinguished vertex in the reverse
orientation must both attain the absolute endpoint bound. -/
theorem saturatedReverse (a b c d e f p δ : K[X]) (u : K)
    (hu : u ≠ 0) (hp : p.natDegree = 8) (hd : δ.natDegree = 12)
    (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 6) (hc : c.natDegree ≤ 7)
    (h₁ : d.natDegree ≤ 7) (h₂ : e.natDegree ≤ 7) (h₃ : f.natDegree ≤ 6)
    (eq : a*b*c = C u*δ*p ∨ d*e*f = C u*δ*p) :
    d.natDegree = 7 ∧ e.natDegree = 7 ∧ f.natDegree = 6 := by
  have pn : p ≠ 0 := by intro he; simp [he] at hp
  have dn : δ ≠ 0 := by intro he; simp [he] at hd
  have deg : (C u*δ*p).natDegree = 20 := by
    have cn := C_ne_zero.mpr hu
    rw [natDegree_mul (mul_ne_zero cn dn) pn,natDegree_mul cn dn,natDegree_C,hd,hp]
  rcases eq with h | h
  · have cap := productCap ha hb hc
    rw [h,deg] at cap
    contradiction
  have cap := productCap (le_refl d.natDegree) (le_refl e.natDegree) (le_refl f.natDegree)
  rw [h,deg] at cap
  omega

end Char2Symplectic.Network
