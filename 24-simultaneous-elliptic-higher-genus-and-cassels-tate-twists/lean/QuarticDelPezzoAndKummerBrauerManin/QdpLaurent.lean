module
public import QuarticDelPezzoAndKummerBrauerManin.QdpShear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {K : Type} [Field K]

theorem laurent_two [CharP K 2] : CharP (LaurentSeries K) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  simpa only [map_ofNat, map_zero] using congrArg (HahnSeries.C (Γ := ℤ) : K →+* LaurentSeries K) (CharTwo.two_eq_zero (R := K))

noncomputable def uniformizer (K : Type) [Field K] : LaurentSeries K := HahnSeries.single 1 1

theorem unit_perturbation (c : K) :
    (1 : LaurentSeries K) + uniformizer K * HahnSeries.C c ≠ 0 := by
  intro h
  have e := congrArg (fun f : LaurentSeries K => f.coeff 0) h
  simp [uniformizer,HahnSeries.C_apply,HahnSeries.single_mul_single,
    HahnSeries.coeff_add,HahnSeries.coeff_one] at e

variable {V : Type} [AddCommGroup V] [Module (LaurentSeries K) V]

noncomputable def perturb (l : V →ₗ[LaurentSeries K] LaurentSeries K) (v : V) (c : K)
    (h : l v = HahnSeries.C c) : V ≃ₗ[LaurentSeries K] V :=
  LinearEquiv.ofBijective (shear l v (uniformizer K))
    ⟨shear_injective l v _ (by rw [h]; exact unit_perturbation c),
     shear_onto l v _ (by rw [h]; exact unit_perturbation c)⟩

theorem perturb_formula (l : V →ₗ[LaurentSeries K] LaurentSeries K) (v : V) (c : K)
    (h : l v = HahnSeries.C c) (x : V) :
    perturb l v c h x = x + (uniformizer K * l x) • v := rfl

end Qdp
