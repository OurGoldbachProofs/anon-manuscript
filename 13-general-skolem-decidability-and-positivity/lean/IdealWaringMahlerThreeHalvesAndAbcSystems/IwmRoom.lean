module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

/-- Work in the coordinate y = 3x. Integer holes protect two successive times. -/
def Safe (y : ℝ) : Prop := ∀ j : ℕ, y < j → y ≤ j - 1/45

def Cell (a y : ℝ) : Prop := a ≤ y ∧ y ≤ a + 1/5

def Inside (a b : ℝ) : Prop := ∀ y, Cell b (9/4*y) → Cell a y

def Clear (a : ℝ) : Prop := ∀ y, Cell a y → Safe y

theorem room (a t : ℝ) : ∃ b : ℝ, Inside a b ∧ ∀ y, Cell b (9/4*y) → y ≠ t := by
  by_cases h : t ≤ a+1/10
  · refine ⟨9/4*(a+1/9), ?_, ?_⟩
    · rintro y ⟨h1,h2⟩
      constructor <;> linarith
    · rintro y ⟨h1,h2⟩
      linarith
  · refine ⟨9/4*a, ?_, ?_⟩
    · rintro y ⟨h1,h2⟩
      constructor <;> linarith
    · rintro y ⟨h1,h2⟩
      linarith

theorem right_clear (j : ℕ) : Clear (9/4*(j:ℝ)) := by
  rintro y ⟨hl,hr⟩ k hk
  have h : 9*j < 4*k := by exact_mod_cast (by linarith : 9*(j:ℝ) < 4*k)
  have h1 : 9*(j:ℝ)+1 ≤ 4*k := by exact_mod_cast (show 9*j+1 ≤ 4*k from h)
  linarith

theorem left_clear (j : ℕ) : Clear (9/4*((j:ℝ)-1/9)) := by
  rintro y ⟨hl,hr⟩ k hk
  have h : 9*j < 4*k + 1 := by exact_mod_cast (by linarith : 9*(j:ℝ) < 4*k + 1)
  have h1 : 9*(j:ℝ) ≤ 4*k := by exact_mod_cast (show 9*j ≤ 4*k by omega)
  linarith

end Iwm
