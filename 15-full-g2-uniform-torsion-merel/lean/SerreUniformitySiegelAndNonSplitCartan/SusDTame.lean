import SerreUniformitySiegelAndNonSplitCartan.SusDReduction
import SerreUniformitySiegelAndNonSplitCartan.SusDSplitting
import SerreUniformitySiegelAndNonSplitCartan.SusDStabilizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open MulAction

/-- Count the fixed lines over the quadratic field without invoking a classification
of finite subgroups of a projective linear group. -/
theorem tame_projective_action : TameOrbit := by
  intro p H _ hn
  let K := GaloisField p.val 2
  let X := Projectivization K (Fin 2 → K)
  let f : H →* GL (Fin 2) K := (toQuadratic p).comp H.subtype
  have hi : Function.Injective f := (quadratic_injective p).comp Subtype.val_injective
  have hc : ∀ g : H, p.val.Coprime (orderOf (f g)) := by
    intro g
    apply p.property.coprime_iff_not_dvd.mpr
    exact fun hd => hn (hd.trans ((orderOf_map_dvd f g).trans (orderOf_dvd_natCard g)))
  let act : MulAction H X := MulAction.compHom X f
  let S := (MulAction.toPermHom H X).ker
  refine ⟨X,inferInstance,inferInstance,act,S,?_,?_,?_⟩
  · intro x g hg
    exact Equiv.congr_fun (MonoidHom.mem_ker.mp hg) x
  · intro g hg
    obtain ⟨r,hr⟩ := quadratic_eigenvalue g.val
    have ns : ∀ a : K, (f g).val ≠ a • (1 : Matrix (Fin 2) (Fin 2) K) := by
      intro a ha
      apply hg
      apply MonoidHom.mem_ker.mpr
      exact Equiv.ext (scalar_action (f g) a ha)
    exact two_fixed (f g) (hc g) ns r hr
  · intro x g hg h hh
    apply hi
    rw [map_mul,map_mul]
    apply stabilizer_commute (f g) (f h) _ x hg hh (p := p.val)
    rw [← map_mul,← map_inv,← map_mul,← map_mul]
    exact hc _

/-- The bounded-index Dickson reduction needed for the two geometric branches. -/
theorem dickson : DicksonInput := dicksonReduction tame_projective_action

end SerreUniformitySiegelAndNonSplitCartan
