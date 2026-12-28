import SolvableDescentAndGrunwaldSystems.SdgSplitting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {G H A : Type*} [Group G] [Group H] [AddCommGroup A]

theorem lift_normalized (c : G → G → A) (hc : cocycle c) (ρ : H →* G)
    (u : H → A) (hu : solvesDefect c ρ u) : u 1 = 0 := by
  have he := hu 1 1
  rw [one_mul,map_one,hc.1,add_zero] at he
  exact (add_eq_left.mp he.symm)

theorem real_place_obstruction (c : G → G → A) (hc : cocycle c) (ρ : H →* G)
    (s : H) (hs : s*s = 1) (hd : ∀ a, a+a+c (ρ s) (ρ s) ≠ 0) :
    ¬ ∃ u, solvesDefect c ρ u := by
  rintro ⟨u,hu⟩
  have he := hu s s
  rw [hs,lift_normalized c hc ρ u hu] at he
  exact hd _ he.symm

theorem gauge_square (c : G → G → A) (v : G → A) (hv : v 1 = 0) (s : G) (hs : s*s = 1) :
    changeSection c v s s = c s s + (v s + v s) := by
  rw [changeSection,hs,hv,sub_zero,add_assoc]

end SolvableDescentAndGrunwaldSystems
