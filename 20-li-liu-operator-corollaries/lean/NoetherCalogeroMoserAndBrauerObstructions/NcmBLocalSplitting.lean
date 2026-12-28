import NoetherCalogeroMoserAndBrauerObstructions.NcmBCocycle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

/-- If the middle character is nonzero on a commuting family, it spans both
characters there. The quarter phase gives an explicit primitive. -/
theorem brauerAlpha_splits (H : Subgroup Brauer64)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x*y = y*x) :
    SplitsOnSubgroup brauerAlpha H := by
  by_cases h : ∃ z ∈ H, z.m = 1
  · obtain ⟨z,hz,ez⟩ := h
    have rel (y : Brauer64) (hy : y ∈ H) : brauerLow y.l = y.m * brauerLow z.l := by
      have e := brauerCoordinate_symm (hH z hz y hy)
      rw [ez, one_mul] at e
      exact e
    rcases brauerBit_cases (brauerLow z.l) with hzero|hone
    · refine ⟨fun _ => 0, fun x _ y hy => ?_⟩
      simp [brauerAlpha, rel y hy, hzero]
    · refine ⟨fun g => brauerLiftBit g.m, fun x _ y hy => ?_⟩
      simp only [brauerAlpha, rel y hy, hone, mul_one, brauerMiddle_mul, brauerLiftBit_defect]
  · refine ⟨fun _ => 0, fun x hx y _ => ?_⟩
    have ex := (brauerBit_cases x.m).resolve_right (fun e => h ⟨x,hx,e⟩)
    simp [brauerAlpha,ex]

noncomputable def brauerRepresentative : unramifiedCocycles Brauer64 :=
  ⟨brauerAlpha, brauerAlpha_cocycle, fun H hH => brauerAlpha_splits H hH.1⟩

noncomputable def brauerClass : BogomolovMultiplier Brauer64 :=
  QuotientAddGroup.mk brauerRepresentative

theorem brauerClass_double : brauerClass + brauerClass = 0 := by
  have h : brauerRepresentative + brauerRepresentative = 0 :=
    Subtype.ext (funext fun g => funext fun j => brauerAlpha_two_torsion g j)
  unfold brauerClass
  rw [← QuotientAddGroup.mk_add, h, QuotientAddGroup.mk_zero]

end NoetherCalogeroMoserAndBrauerObstructions
