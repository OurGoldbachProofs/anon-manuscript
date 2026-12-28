import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable {G J : Type*} [Group G] [Fintype G] [MulAction G J]

/-- The identity obtained by summing a cocycle over its second argument. -/
theorem wang_coordinate_sum (d : G → J →₀ ℤ)
    (hd : ∀ g h, d (g*h) = d g + g • d h) (g : G) (i : J) :
    (∑ h, d h i) = (∑ h, d h (g⁻¹ • i)) + (Fintype.card G : ℤ) * d g i := by
  calc
    _ = ∑ h, d (g*h) i := (Equiv.sum_comp (Equiv.mulLeft g) (fun h => d h i)).symm
    _ = _ := by
      simp only [hd, Finsupp.add_apply, Finsupp.comapSMul_apply,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact add_comm _ _

/-- In particular, for a permutation commuting with the action, H¹ of the
fixed lattice vanishes. Taking a coordinatewise floor preserves the fixed
condition. The argument works for an arbitrary finite acting group. -/
theorem wang_fixed_first_cohomology (σ : J ≃ J) (d : G → wangFixed σ)
    (hd : ∀ g h, (d (g*h)).val = (d g).val + g • (d h).val) :
    ∃ t : wangFixed σ, ∀ g, (d g).val = t.val - g • t.val := by
  let b : wangFixed σ := ⟨∑ g, (d g).val, by
    intro i
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl (fun g _ => wangFixed_apply _ _)⟩
  refine ⟨wangFloor b (Fintype.card G), fun g => ?_⟩
  ext i
  have e := wang_coordinate_sum (fun h => (d h).val) hd g i
  have hn : (Fintype.card G : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr Fintype.card_ne_zero
  rw [Finsupp.sub_apply, Finsupp.comapSMul_apply]
  change (d g).val i = (∑ h, (d h).val) i / (Fintype.card G : ℤ) -
    (∑ h, (d h).val) (g⁻¹ • i) / (Fintype.card G : ℤ)
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, e,
    Int.add_mul_ediv_left _ _ hn, add_sub_cancel_left]

end NoetherCalogeroMoserAndBrauerObstructions
