import SolvableDescentAndGrunwaldSystems.SdgAvoidance
import SolvableDescentAndGrunwaldSystems.SdgIntegration

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] [Fintype A] {m n r : ℕ}

theorem punctured_card [DecidableEq A] : Fintype.card {a : A // a ≠ 0} = Fintype.card A - 1 := by
  classical
  rw [Fintype.card_subtype_compl (fun a : A => a = 0), Fintype.card_subtype_eq]

theorem smith_rectangular
    (h : (((Fintype.card A - 1) ^ (r+1)) ^ (n+1)) ^ (m+1) <
      ((Fintype.card A ^ r) ^ n) ^ m) :
    ∃ g : Fin m → Fin n → Fin r → A, forcesAll g := by
  classical
  by_contra! hn
  have hs : Function.Surjective (avoided (A := A) (m := m) (n := n) (r := r)) := by
    intro g
    exact by_contradiction (fun hv => hn g ((forcing_iff g).mpr hv))
  have hc := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fun, Fintype.card_fin, punctured_card] at hc
  exact h.not_ge hc

end SolvableDescentAndGrunwaldSystems
