import SolvableDescentAndGrunwaldSystems.SdgCentralCoordinates
import SolvableDescentAndGrunwaldSystems.SdgCentralSpan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem compositum_signs (S : AddSubgroup ((I × J) → ZMod 2))
    (h : ∀ (a : I) (b : J),
      (fun t : I × J => wedgeBit (if t.1=a then 1 else 0,0)
          (0,if t.2=b then 1 else 0)) ∈ S) (v : I × J → ZMod 2) : v ∈ S := by
  apply all_signs S _ v
  rintro ⟨a,b⟩
  have he : toggle (a,b) = (fun t : I × J => wedgeBit (if t.1=a then 1 else 0,0)
      (0,if t.2=b then 1 else 0)) := by
    funext t
    exact (isolating_commutator a t.1 b t.2).symm
  rw [he]
  exact h a b

theorem central_surjection {G : Type*} [AddGroup G] (π : G →+ ((I × J) → ZMod 2))
    (h : ∀ a b, ∃ g, ∀ i j, π g (i,j) =
      wedgeBit (if i=a then 1 else 0,0) (0,if j=b then 1 else 0)) :
    Function.Surjective π := by
  intro v
  apply compositum_signs π.range _ v
  intro a b
  obtain ⟨g,hg⟩ := h a b
  exact ⟨g,funext fun t => hg t.1 t.2⟩

end SolvableDescentAndGrunwaldSystems
