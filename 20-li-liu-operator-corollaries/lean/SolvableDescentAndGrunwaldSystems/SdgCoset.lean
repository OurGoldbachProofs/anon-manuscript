import SolvableDescentAndGrunwaldSystems.SdgAdjacentKernel
import SolvableDescentAndGrunwaldSystems.SdgTranslation
import SolvableDescentAndGrunwaldSystems.SdgAvoidance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] {m n r : ℕ}

theorem all_integrals (f : Fin (m+1) → Fin (n+1) → Fin (r+1) → A)
    (g : Fin m → Fin n → Fin r → A) :
    adjacent f = g ↔ ∃ a b c, f = fun i j k => integrateGrid g i j k + faces a b c i j k := by
  constructor
  · intro h
    have hz : adjacent (fun i j k => f i j k - integrateGrid g i j k) = 0 := by
      funext i j k
      change delta _ _ _ _ _ _ _ = 0
      rw [delta_sub f (integrateGrid g)]
      exact sub_eq_zero.mpr (congrFun (congrFun (congrFun (h.trans (adjacent_integral g).symm) i) j) k)
    obtain ⟨a,b,c,he⟩ := (adjacent_kernel _).mp hz
    refine ⟨a,b,c,?_⟩
    funext i j k
    exact sub_eq_iff_eq_add'.mp (congrFun (congrFun (congrFun he i) j) k)
  · rintro ⟨a,b,c,rfl⟩
    rw [adjacent_faces,adjacent_integral]

theorem robust_criterion (g : Fin m → Fin n → Fin r → A) :
    forcesAll g ↔ ∀ a b c t, ∃ i j k, integrateGrid g i j k + faces a b c i j k = t := by
  constructor
  · exact fun h a b c => h _ ((all_integrals _ _).mpr ⟨a,b,c,rfl⟩)
  · intro h f hf
    obtain ⟨a,b,c,rfl⟩ := (all_integrals f g).mp hf
    exact h a b c

end SolvableDescentAndGrunwaldSystems
