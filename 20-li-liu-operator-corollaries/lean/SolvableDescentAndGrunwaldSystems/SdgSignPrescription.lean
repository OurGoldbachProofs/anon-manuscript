import SolvableDescentAndGrunwaldSystems.SdgProductGrid
import SolvableDescentAndGrunwaldSystems.SdgDisjointPairs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {I G : Type} [Fintype I] [DecidableEq I] [AddGroup G] {m n r : ℕ}

theorem program_signs
    (π : G →+ ((I × Fin (m+1)) × Fin (n+1) → ZMod 2))
    (h : ∀ a b, ∃ u, ∀ i j, π u (i,j) =
      wedgeBit (if i=a then 1 else 0,0) (0,if j=b then 1 else 0))
    (g : Fin m → Fin n → Fin r → (I → ZMod 2)) :
    ∃ z : Fin (r+1) → G,
      adjacent (fun x y k i => π (z k) ((i,x),y)) = g := by
  choose z hz using fun k => central_surjection π h
    (fun t => bitPlane g t.1.1 k t.1.2 t.2)
  refine ⟨z,?_⟩
  have e : (fun x y k i => π (z k) ((i,x),y)) = integrateGrid g := by
    funext x y k i
    exact congrFun (hz k) ((i,x),y)
  rw [e,adjacent_integral]

end SolvableDescentAndGrunwaldSystems
