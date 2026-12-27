import BergeFulkersonAndCubicMatchingSystems.BfmFlowerGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! The left and right rail colours alternate a binary invariant.
For a permutation it records cyclic order. With a repeated colour it
compares that colour to the missing one. This treats both cases in a
single elementary transition check with no dependence on the length. -/

variable {k : Nat}

theorem parityFlipImpossible (b : Col k → Bool)
    (h : ∀ i, b (next i) = !(b i)) : False := by
  have step (a : Nat) (ha : a < 2*k+2) :
      b ⟨a+1, by omega⟩ = !(b ⟨a, by omega⟩) := by
    have hs := h ⟨a, by omega⟩
    simp only [next, show a ≠ 2*k+2 by omega, ↓reduceIte] at hs
    exact hs
  have along : ∀ (a : Nat) (ha : a ≤ k+1),
      b ⟨2*a, by omega⟩ = b 0 := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih =>
      intro ha
      have h₁ := step (2*a+1) (by omega)
      rw [step (2*a) (by omega), Bool.not_not, ih (by omega)] at h₁
      exact h₁
  have hlast := h ⟨2*k+2, by omega⟩
  simp only [next, ↓reduceIte] at hlast
  change b 0 = !(b ⟨2*(k+1), by omega⟩) at hlast
  rw [along (k+1) (Nat.le_refl _)] at hlast
  cases hb : b 0 <;> simp [hb] at hlast

abbrev Colour := Fin 3

def Tait (k : Nat) : Prop :=
  ∃ f : Edge k → Colour, ∀ v, f (graph k v).1 ≠ f (graph k v).2.1 ∧
    f (graph k v).1 ≠ f (graph k v).2.2 ∧ f (graph k v).2.1 ≠ f (graph k v).2.2

def gap (a b : Colour) : Nat := 3 - a.val - b.val

theorem third :
    ∀ a b c : Colour, a ≠ b ∧ a ≠ c ∧ b ≠ c → a.val = gap b c := by decide +kernel

def sign (a b c : Colour) : Bool :=
  if a = b then decide (a.val < gap a c)
  else if a = c then decide (a.val < gap a b)
  else if b = c then decide (b.val < gap a b)
  else decide ((a.val + 1) % 3 = b.val)

set_option maxHeartbeats 1000000 in
theorem transition :
    ∀ a b c d e f : Colour,
      d ≠ a → e ≠ c → f ≠ b →
      gap d a ≠ gap e c → gap d a ≠ gap f b → gap e c ≠ gap f b →
      sign d e f = !(sign a b c) := by decide +kernel

def state (g : Edge k → Colour) (i : Col k) : Bool :=
  sign (g (i, .aa)) (g (i, .cd)) (g (i, .dc))

theorem flip (g : Edge k → Colour)
    (h : ∀ v, g (graph k v).1 ≠ g (graph k v).2.1 ∧
      g (graph k v).1 ≠ g (graph k v).2.2 ∧ g (graph k v).2.1 ≠ g (graph k v).2.2)
    (i : Col k) : state g (next i) = !(state g i) := by
  have ha := h (next i, .a)
  have hb := h (next i, .b)
  have hc := h (next i, .c)
  have hd := h (next i, .d)
  simp only [graph, prevNext] at ha hb hc hd
  refine transition _ _ _ _ _ _ ha.2.2 hc.2.2 hd.2.2 ?_ ?_ ?_
  · rw [← third _ _ _ ha, ← third _ _ _ hc]
    exact fun he => hb.1 (Fin.ext he)
  · rw [← third _ _ _ ha, ← third _ _ _ hd]
    exact fun he => hb.2.1 (Fin.ext he)
  · rw [← third _ _ _ hc, ← third _ _ _ hd]
    exact fun he => hb.2.2 (Fin.ext he)

theorem flowerNotTait (k : Nat) : ¬ Tait k := by
  rintro ⟨g, h⟩
  exact parityFlipImpossible (state g) (flip g h)

end Bfm.Flower
