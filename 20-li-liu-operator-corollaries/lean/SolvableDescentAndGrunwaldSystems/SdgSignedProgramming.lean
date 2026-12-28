import SolvableDescentAndGrunwaldSystems.SdgSignPrescription
import SolvableDescentAndGrunwaldSystems.SdgTranslation
import SolvableDescentAndGrunwaldSystems.SdgRealization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {I G : Type} [Fintype I] [DecidableEq I] [AddGroup G] {m n r : ℕ}

theorem force_prescribed_grid
    (π : G →+ ((I × Fin (m+1)) × Fin (n+1) → ZMod 2))
    (h : ∀ a b, ∃ u, ∀ i j, π u (i,j) =
      wedgeBit (if i=a then 1 else 0,0) (0,if j=b then 1 else 0))
    (g : Fin m → Fin n → Fin r → (I → ZMod 2)) (hg : forcesAll g) :
    ∃ z : Fin (r+1) → G, ∀ a b c t, ∃ x y k,
      (fun i => π (z k) ((i,x),y)) + faces a b c x y k = t := by
  obtain ⟨z,hz⟩ := program_signs π h g
  refine ⟨z,fun a b c => hg _ ?_⟩
  exact (adjacent_faces (fun x y k i => π (z k) ((i,x),y)) a b c).trans hz

end SolvableDescentAndGrunwaldSystems
