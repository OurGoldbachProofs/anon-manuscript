import SolvableDescentAndGrunwaldSystems.SdgSplitting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G H A : Type*} [Group G] [Group H] [AddCommGroup A]

theorem commuting_obstruction (c : G → G → A) (ρ : H →* G) (x y : H) (h : x*y = y*x)
    (hc : c (ρ x) (ρ y) ≠ c (ρ y) (ρ x)) : ¬ ∃ u, solvesDefect c ρ u := by
  rintro ⟨u,hu⟩
  have he := hu x y
  rw [h,hu y x, add_comm (u y)] at he
  exact hc (add_left_cancel he.symm)

theorem commutator_invariant (c : G → G → A) (u : G → A) (x y : G) (h : x*y = y*x) :
    changeSection c u x y - changeSection c u y x = c x y - c y x := by
  unfold changeSection
  rw [h]
  abel

end SolvableDescentAndGrunwaldSystems
