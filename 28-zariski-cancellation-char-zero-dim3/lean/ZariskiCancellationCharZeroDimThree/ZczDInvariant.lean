import ZariskiCancellationCharZeroDimThree.ZczDOrbits
import Mathlib.RingTheory.LocalProperties.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

theorem invariant_local [IsLocalRing R] {c : k} (hc : 2*c = 1)
    {p : A₁ k} (hx : p ∈ expFixed (shearX k)) (hy : p ∈ expFixed (shearY k))
    (f : A₁ k →ₐ[k] R) : f p = algebraMap k R (pole k p) := by
  have h2 := half_map c hc R
  obtain ⟨s, hs⟩ := exists_shear_unit h2 (quadric_map f)
  let g := expPoint (shearY k) f s
  have hu : IsUnit (g (x k)) := by unfold g; rw [shearY_x]; exact hs
  obtain ⟨t, hz, h0⟩ := shear_to_axis g hu
  let q := expPoint (shearX k) g t
  calc
    f p = g p := (expFixed_eval hy f s).symm
    _ = q p := (expFixed_eval hx g t).symm
    _ = expPoint (shearY k) q (-algebraMap k R c * q (x k)) p := (expFixed_eval hy q _).symm
    _ = _ := by rw [shear_to_pole h2 q hz h0]; rfl

/-- The two specified invariant rings intersect in the scalars. Localization
handles even nilpotent base rings, without cancelling an unknown coordinate. -/
theorem invariant_global {c : k} (hc : 2*c = 1) {p : A₁ k}
    (hx : p ∈ expFixed (shearX k)) (hy : p ∈ expFixed (shearY k)) :
    p = algebraMap k (A₁ k) (pole k p) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_localization
  intro I hI
  rw [map_sub, sub_eq_zero]
  let R := Localization.AtPrime I
  have he := invariant_local (R := R) hc hx hy (IsScalarTower.toAlgHom k (A₁ k) R)
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply k (A₁ k) R] at he
  exact he

theorem fixed_inf {c : k} (hc : 2*c = 1) :
    expFixed (shearX k) ⊓ expFixed (shearY k) = ⊥ := by
  apply bot_unique
  intro p hp
  exact ⟨pole k p, (invariant_global hc hp.1 hp.2).symm⟩

theorem ML_exp_A₁ {c : k} (hc : 2*c = 1) : ML_exp k (A₁ k) = ⊥ := by
  apply bot_unique
  rw [← fixed_inf hc]
  exact le_inf (ML_exp_le_fixed (shearX_action k)) (ML_exp_le_fixed (shearY_action k))

end ZariskiCancellationCharZeroDimThree.Danielewski
