import SolvableDescentAndGrunwaldSystems.SdgAdjacent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] {m n r : ℕ}

theorem adjacent_integral (g : Fin m → Fin n → Fin r → A) :
    adjacent (integrateGrid g) = g := by
  funext i j k
  unfold adjacent
  rw [delta_as_square]
  simp only [integrateGrid, prefix_step, square]
  have h (v : Fin (r+1)) := prefix_step (fun b => prefixSum (g i b) v) j
  have ht := prefix_step (g i j) k
  have hu := h k.succ
  have hv := h k.castSucc
  exact (by rw [← ht, ← hu, ← hv]; abel)

theorem adjacent_onto :
    Function.Surjective (adjacent (A := A) (m := m) (n := n) (r := r)) :=
  fun g => ⟨_, adjacent_integral g⟩

end SolvableDescentAndGrunwaldSystems
