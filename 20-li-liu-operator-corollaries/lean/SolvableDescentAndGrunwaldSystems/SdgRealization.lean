import SolvableDescentAndGrunwaldSystems.SdgSmithCounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A X : Type*} [AddCommGroup A] {m n r : ℕ}

theorem customizable_zero (f : X → Fin (m+1) → Fin (n+1) → Fin (r+1) → A)
    (ok : X → Prop) (g : Fin m → Fin n → Fin r → A) (hg : forcesAll g)
    (h : ∃ x, ok x ∧ adjacent (f x) = g) :
    ∃ x i j k, ok x ∧ f x i j k = 0 := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨i,j,k,ht⟩ := hg _ he 0
  exact ⟨x,i,j,k,hx,ht⟩

theorem smith_surjection [Fintype A]
    (f : X → Fin (m+1) → Fin (n+1) → Fin (r+1) → A)
    (ok : X → Prop) (h : ∀ g, ∃ x, ok x ∧ adjacent (f x) = g)
    (hc : (((Fintype.card A - 1) ^ (r+1)) ^ (n+1)) ^ (m+1) <
      ((Fintype.card A ^ r) ^ n) ^ m) :
    ∃ x, ok x ∧ ∀ t, ∃ i j k, f x i j k = t := by
  obtain ⟨g,hg⟩ := smith_rectangular hc
  obtain ⟨x,hx,he⟩ := h g
  exact ⟨x,hx,hg _ he⟩

end SolvableDescentAndGrunwaldSystems
