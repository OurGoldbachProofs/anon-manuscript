import SolvableDescentAndGrunwaldSystems.SdgAvoidance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! For two colors a nonzero third difference forces both colors. -/
variable {m n r : ℕ}

theorem binary_forces (g : Fin m → Fin n → Fin r → ZMod 2) :
    forcesAll g ↔ g ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨i,j,k,he⟩ := h (fun _ _ _ => 0) (by ext; simp [adjacent,delta,square]) 1
    exact zero_ne_one he
  · intro h
    rw [forcing_iff]
    rintro ⟨f,rfl⟩
    have hc (i j k) : (f i j k).val = 1 := by
      have t : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact t _ (f i j k).property
    apply h
    funext i j k
    simp [avoided, adjacent, delta, square, hc]

theorem binary_two_levels : forcesAll (fun (_ _ _ : Fin 1) => (1 : ZMod 2)) := by
  rw [binary_forces]
  exact fun e => one_ne_zero (congrFun (congrFun (congrFun e 0) 0) 0)

end SolvableDescentAndGrunwaldSystems
