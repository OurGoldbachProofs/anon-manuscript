import SolvableDescentAndGrunwaldSystems.SdgShortAxis
import SolvableDescentAndGrunwaldSystems.SdgAvoidance
import SolvableDescentAndGrunwaldSystems.SdgIntegration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] [Fintype A] {m n r : ℕ}

theorem no_forcing_short (g : Fin m → Fin n → Fin r → A) (h : m + 1 < Fintype.card A) :
    ¬ forcesAll g := by
  obtain ⟨f,hf⟩ := adjacent_onto g
  obtain ⟨u,hu,hn⟩ := avoid_by_short_axis f h
  intro hall
  obtain ⟨i,j,k,he⟩ := hall u (hu.trans hf) 0
  exact hn i j k he

theorem single_cube_failure (a : A) (h : 2 < Fintype.card A) :
    ∃ f : Fin 2 → Fin 2 → Fin 2 → A, adjacent f = (fun _ _ _ => a) ∧
      ∀ i j k, f i j k ≠ 0 := by
  obtain ⟨u,hu,hn⟩ := avoid_by_short_axis
    (integrateGrid (m := 1) (n := 1) (r := 1) (fun _ _ _ => a)) h
  exact ⟨u,hu.trans (adjacent_integral _),hn⟩

end SolvableDescentAndGrunwaldSystems
