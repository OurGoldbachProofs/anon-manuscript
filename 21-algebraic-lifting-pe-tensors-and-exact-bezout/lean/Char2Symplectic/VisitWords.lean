import Char2Symplectic.Response

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
open Module

/-- In the five-visit path, each of the two endpoint variables has
two occurrences. Each needs precisely one additional power. -/
def visitSum (f : V →ₗ[K] K) (A B C : End K V) (v : V) : K :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    f ((A ^ i.val) ((B ^ j.val) (C ((A ^ (1-i.val)) ((B ^ (1-j.val)) v)))))

theorem distributeVisits (f : V →ₗ[K] K) (A B C : End K V) (v : V) :
    visitSum f A B C v =
      f (C (A (B v))) + f (B (C (A v))) + (f (A (C (B v))) + f (A (B (C v)))) := by
  simp [visitSum,Fin.sum_univ_two]

/-- The functional f is pairing on the left by the initial vector.
The eigenvalue hypotheses on f use the shifted adjoints. -/
theorem fiveVisits {f : V →ₗ[K] K} {A B C : End K V} {v : V} {a b c d : K}
    (ha : A v = a • v) (hc : C v = c • v)
    (hb : ∀ u, f (B u) = b * f u) (hd : ∀ u, f (C u) = d * f u)
    (base : f v = 0) (ab : f (A (B v)) = 0) (acb : f (A (C (B v))) = 0) :
    visitSum f A B C v + f v = 0 := by
  rw [distributeVisits,hd,hb,hd,ha,hc]
  simp [ab,acb,base]

/-- The analogous six visits for a four-cycle. Here C in the
convolution is the identity because the two interior visits
both supply just their first coefficient. -/
theorem sixVisits {f : V →ₗ[K] K} {A B : End K V} {v : V} {a b : K}
    (ha : A v = a • v) (hb : ∀ u, f (B u) = b * f u)
    (base : f v = 0) (ab : f (A (B v)) = 0) :
    visitSum f A B 1 v = 0 := by
  have h := fiveVisits (C := 1) (c := 1) (d := 1) ha (by simp) hb (by simp) base ab ab
  simpa [base] using h

theorem triangleEnd {direct : Bool} (u w : Budget direct)
    (first : u.b = 2 → (if direct then 8-w.x else w.x) ≤ 2)
    {f : V →ₗ[K] K} {A B C : End K V} {v : V} {a b c d : K}
    (ha : u.x = 3 → A v = a • v) (hc : u.y = 3 → C v = c • v)
    (hb : u.y = 3 → ∀ z, f (B z) = b * f z)
    (hd : u.x = 3 → ∀ z, f (C z) = d * f z)
    (base : f v = 0) (ab : f (A (B v)) = 0) (acb : u.b > 2 → f (A (C (B v))) = 0)
    (lead : direct = true → u.x = 3 → u.y = 3 → u.a = 2 → visitSum f A B C v + f v ≠ 0) :
    False := by
  obtain ⟨h,x,y,p,q⟩ := lastProfile u w first
  exact lead h x y p (fiveVisits (ha x) (hc y) (hb y) (hd x) base ab (acb (by omega)))

end Char2Symplectic.Network
