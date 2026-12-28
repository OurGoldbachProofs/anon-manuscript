import SolvableDescentAndGrunwaldSystems.SdgGauge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G H A : Type*} [Group G] [Group H] [AddCommGroup A]

def solvesDefect (c : G → G → A) (ρ : H →* G) (u : H → A) : Prop :=
  ∀ x y, u (x*y) = u x + u y + c (ρ x) (ρ y)

theorem lift_criterion (c : G → G → A) (ρ : H →* G) (u : H → A) :
    solvesDefect c ρ u ↔
    ∀ x y, (u (x*y),ρ (x*y)) = centralMul c (u x,ρ x) (u y,ρ y) := by
  simp [solvesDefect,centralMul]

theorem gauge_lift (c : G → G → A) (ρ : H →* G) (u : H → A)
    (hu : solvesDefect c ρ u) (v : G → A) :
    solvesDefect (changeSection c v) ρ (fun x => u x - v (ρ x)) := by
  intro x y
  dsimp only
  rw [hu, map_mul, changeSection]
  abel

theorem solution_difference (c : G → G → A) (ρ : H →* G) (u v : H → A)
    (hu : solvesDefect c ρ u) (hv : solvesDefect c ρ v) (x y : H) :
    u (x*y) - v (x*y) = (u x - v x) + (u y - v y) := by
  rw [hu,hv]
  abel

end SolvableDescentAndGrunwaldSystems
