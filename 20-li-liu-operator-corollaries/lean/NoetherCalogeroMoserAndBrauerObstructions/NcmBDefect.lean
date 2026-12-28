import NoetherCalogeroMoserAndBrauerObstructions.NcmBCohomology

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

variable {G : Type} [Group G]

/-- Compare the words xy and yxz in the central extension. -/
def brauerWordDefect (c : G → G → BrauerPhase) (x y z : G) : BrauerPhase :=
  c x y - c y x - c (y*x) z

theorem brauerWordDefect_coboundary (c : G → G → BrauerPhase)
    (f : G → BrauerPhase) (hf : ∀ x y, c x y = f x + f y - f (x*y))
    (x y z : G) (h : x*y = y*x*z) : brauerWordDefect c x y z = - f z := by
  unfold brauerWordDefect
  rw [hf, hf, hf, h]
  abel

/-- Equal commutators with distinct defects rule out *all* circle coboundaries. -/
theorem bogomolov_defect_obstruction (c : unramifiedCocycles G)
    (x y u v z : G) (h : x*y = y*x*z) (k : u*v = v*u*z)
    (d : brauerWordDefect c.val x y z ≠ brauerWordDefect c.val u v z) :
    (QuotientAddGroup.mk c : BogomolovMultiplier G) ≠ 0 := by
  intro he
  obtain ⟨f,hf⟩ := (bogomolov_zero_iff c).mp he
  exact d ((brauerWordDefect_coboundary _ f hf _ _ _ h).trans
    (brauerWordDefect_coboundary _ f hf _ _ _ k).symm)

end NoetherCalogeroMoserAndBrauerObstructions
