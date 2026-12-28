import SolvableDescentAndGrunwaldSystems.SdgTranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] [Fintype A] {m n r : ℕ}

omit [AddCommGroup A] in
theorem missing_color {X : Type*} [Fintype X] (f : X → A)
    (h : Fintype.card X < Fintype.card A) : ∃ a, ∀ x, f x ≠ a := by
  by_contra! he
  exact h.not_ge (Fintype.card_le_of_surjective f he)

theorem avoid_by_short_axis (f : Fin (m+1) → Fin (n+1) → Fin (r+1) → A)
    (h : m + 1 < Fintype.card A) :
    ∃ u, adjacent u = adjacent f ∧ ∀ i j k, u i j k ≠ 0 := by
  choose c hc using fun j k => missing_color (fun i => f i j k)
    (by simpa only [Fintype.card_fin] using h)
  refine ⟨fun i j k => f i j k - c j k, ?_, fun i j k => sub_ne_zero.mpr (hc j k i)⟩
  funext i j k
  unfold adjacent
  rw [delta_sub f (fun _ => c), omit_left, sub_zero]

end SolvableDescentAndGrunwaldSystems
