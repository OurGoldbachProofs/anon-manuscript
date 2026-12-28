import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallLift
import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable {I J : Type*} [MulAction (ZMod 8)ˣ I] [MulAction (ZMod 8)ˣ J]

/-- The integral floor commutes with every permutation of the coordinates. -/
noncomputable def wangFloor {σ : J ≃ J} (t : wangFixed σ) (n : ℤ) : wangFixed σ :=
  ⟨Finsupp.mapRange (fun x : ℤ => x / n) (by simp) t.val, by
    intro i
    rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, wangFixed_apply]⟩

theorem wang_halve_difference {σ : J ≃ J} (t x : wangFixed σ) (g : (ZMod 8)ˣ)
    (h : x.val + x.val = t.val - g • t.val) :
    (wangFloor t 2 - x).val = g • (wangFloor t 2).val := by
  ext i
  have e := DFunLike.congr_fun h i
  rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.comapSMul_apply] at e
  rw [Finsupp.comapSMul_apply]
  change t.val i / 2 - x.val i = t.val (g⁻¹ • i) / 2
  omega

theorem wang_twice_principal {σ : J ≃ J}
    (j : (I →₀ ℤ) →+ wangFixed σ)
    (ej : ∀ (g : (ZMod 8)ˣ) a, (j (g • a)).val = g • (j a).val)
    (g : (ZMod 8)ˣ) (d : wangFixed σ) (t b z : I →₀ ℤ)
    (hz : j z = d + d) (ht : z = t - g • t + (b+b)) :
    (d - j b).val + (d - j b).val = (j t).val - g • (j t).val := by
  rw [ht, map_add, map_sub, map_add] at hz
  have e : (d - j b) + (d - j b) = j t - j (g • t) := by
    rw [sub_add_sub_comm, ← hz, add_sub_cancel_right]
  rw [← ej]
  exact congrArg Subtype.val e

/-- No equivariant short exact sequence with permutation kernel, a
permutation-fixed middle lattice, and cyclotomic quotient of order eight.
The index sets may be infinite and the commuting permutation arbitrary. -/
theorem wang_permutation_obstruction
    (σ : J ≃ J) (hs : ∀ (g : (ZMod 8)ˣ) i, σ (g • i) = g • σ i)
    (j : (I →₀ ℤ) →+ wangFixed σ) (q : wangFixed σ →+ ZMod 8)
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hex : ∀ x, q x = 0 ↔ ∃ a, j a = x)
    (ej : ∀ (g : (ZMod 8)ˣ) a, (j (g • a)).val = g • (j a).val)
    (eqv : ∀ (g : (ZMod 8)ˣ) (x y : wangFixed σ), y.val = g • x.val → q y = g.val * q x) :
    False := by
  obtain ⟨d,hd,ha⟩ := wang_antisymmetric_lifts σ hs q hq eqv
  obtain ⟨z,hz⟩ := wang_lift_double j q hex d hd
  obtain ⟨t,ht⟩ := wang_orbit_potential z (wang_lift_stabilizer j hj ej d ha z hz)
    (wang_lift_defect σ hs j q hj hex ej eqv d hd z hz)
  refine wangCocycle_global ⟨q (wangFloor (j t) 2), fun g => ?_⟩
  obtain ⟨b,hb⟩ := ht g
  have h := wang_twice_principal j ej g _ t b _ (hz g) hb
  have e := eqv g _ _ (wang_halve_difference _ _ _ h)
  have hqj := (hex (j b)).mpr ⟨b,rfl⟩
  rw [map_sub, map_sub, hqj, sub_zero, hd] at e
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp e).symm))

end NoetherCalogeroMoserAndBrauerObstructions
