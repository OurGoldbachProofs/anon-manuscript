import SolvableDescentAndGrunwaldSystems.SdgTranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Surjectivity in a variation class can be tested by avoiding just one value. -/
variable {A : Type*} [AddCommGroup A] {m n r : ℕ}

def forcesAll (g : Fin m → Fin n → Fin r → A) : Prop :=
  ∀ f, adjacent f = g → ∀ t, ∃ i j k, f i j k = t

def avoided (f : Fin (m+1) → Fin (n+1) → Fin (r+1) → {a : A // a ≠ 0}) :=
  adjacent (fun i j k => (f i j k).val)

theorem forcing_iff (g : Fin m → Fin n → Fin r → A) :
    forcesAll g ↔ g ∉ Set.range avoided := by
  constructor
  · rintro h ⟨f, rfl⟩
    obtain ⟨i,j,k,he⟩ := h (fun i j k => (f i j k).val) rfl 0
    exact (f i j k).property he
  · intro h f hf t
    by_contra! hn
    exact h ⟨fun i j k => ⟨f i j k - t, sub_ne_zero.mpr (hn i j k)⟩,
      (adjacent_translate f t).trans hf⟩

end SolvableDescentAndGrunwaldSystems
