import Char2Symplectic.Suffixes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum

/-- Four consecutive square quadratics with successive translated
overlaps already use an entire pair. A further overlap is impossible. -/
theorem fourSquares {I : Type*} (shift : I → I) (inv : ∀ x, shift (shift x) = x)
    [DecidableEq I] (u v w z : I) (edge : I → ℕ)
    (uv : v = shift u) (vw : w = shift v) (wz : z = shift w)
    (touch : 0 < edge (shift z))
    (budget : ∀ x, (if u = x then 2 else 0) + (if w = x then 2 else 0) +
      edge x ≤ 4) : False := by
  have e : w = u := by rw [vw,uv,inv]
  rw [wz,inv,e] at touch
  have h := budget u
  simp only [e, ↓reduceIte] at h
  omega

/-- Each observer would require an exceptional arc going two steps
backwards. These steps have period three on six sites. -/
theorem sixImpossible (next : Fin 6 → Fin 6)
    (cycle : next (next (next 0)) ≠ 0)
    (forced : ∀ i : Fin 6, next (i+1) = i-1) : False := by
  have a : next 0 = 4 := forced 5
  have b : next 4 = 2 := forced 3
  have c : next 2 = 0 := forced 1
  exact cycle (by rw [a,b,c])

end Char2Symplectic.Spectrum
