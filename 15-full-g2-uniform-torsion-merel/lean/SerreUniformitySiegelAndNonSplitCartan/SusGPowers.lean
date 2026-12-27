import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

theorem shearPow {R : Type*} [CommRing R] {i j : Fin 2} (h : i ≠ j)
    (c : R) (n : ℕ) :
    (SpecialLinearGroup.transvection h c) ^ n =
    SpecialLinearGroup.transvection h ((n : R) * c) := by
  induction n with
  | zero => simp [transvection_coeff_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, transvection_add]

/-- Killing smaller coordinates by powers does not lose any upper or lower shear. -/
theorem isolatePrime {G : Type*} [Group G] {p n : ℕ} [Fact p.Prime]
    (f : G →* SL(2, ZMod p)) (hf : Function.Surjective f)
    (N : Subgroup G) (hn : p.Coprime n) (hN : ∀ g : G, g ^ n ∈ N)
    (x : SL(2, ZMod p)) : ∃ y ∈ N, f y = x := by
  have ne : (n : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff n p).mp ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hn)
  refine SL2.transvection_induction (fun z => ∃ y ∈ N, f y = z) ?_ ?_ x
  · intro i j h c
    obtain ⟨y, hy⟩ := hf (SpecialLinearGroup.transvection h (c / (n : ZMod p)))
    refine ⟨y ^ n, hN y, ?_⟩
    rw [map_pow, hy, shearPow, mul_div_cancel₀ _ ne]
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, N.mul_mem ha hb, map_mul f a b⟩

end SerreUniformitySiegelAndNonSplitCartan.Adelic
