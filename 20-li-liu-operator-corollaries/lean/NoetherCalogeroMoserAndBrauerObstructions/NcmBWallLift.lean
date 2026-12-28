import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallFixed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable {I J : Type*} [MulAction (ZMod 8)ˣ I] [MulAction (ZMod 8)ˣ J]

/-- Local primitives give lifts that sum to zero on each cyclic orbit
because all the units modulo eight have square one. -/
theorem wang_antisymmetric_lifts
    (σ : J ≃ J) (hs : ∀ (g : (ZMod 8)ˣ) i, σ (g • i) = g • σ i)
    (q : wangFixed σ →+ ZMod 8) (hq : Function.Surjective q)
    (eqv : ∀ (g : (ZMod 8)ˣ) (x y : wangFixed σ), y.val = g • x.val → q y = g.val * q x) :
    ∃ d : (ZMod 8)ˣ → wangFixed σ,
      (∀ g, q (d g) = wangCocycle g) ∧ ∀ g, (d g).val + g • (d g).val = 0 := by
  choose r hr using wangCocycle_local
  choose u hu using hq
  refine ⟨fun g => u (r g) - wangFixedShift σ hs g (u (r g)), ?_, ?_⟩
  · intro g
    rw [map_sub, eqv g _ _ (wangFixedShift_val σ hs g (u (r g))), hu, hr]
  · intro g
    change ((u (r g)).val - g • (u (r g)).val) + g • ((u (r g)).val - g • (u (r g)).val) = 0
    rw [smul_sub, ← mul_smul, wangUnit_square, one_smul]
    abel

omit [MulAction (ZMod 8)ˣ I] [MulAction (ZMod 8)ˣ J] in
theorem wang_lift_double {σ : J ≃ J} (j : (I →₀ ℤ) →+ wangFixed σ)
    (q : wangFixed σ →+ ZMod 8) (hex : ∀ x, q x = 0 ↔ ∃ a, j a = x)
    (d : (ZMod 8)ˣ → wangFixed σ) (hd : ∀ g, q (d g) = wangCocycle g) :
    ∃ z : (ZMod 8)ˣ → I →₀ ℤ, ∀ g, j (z g) = d g + d g := by
  have h (g : (ZMod 8)ˣ) := (hex (d g + d g)).mp (by rw [map_add,hd,wangCocycle_double])
  choose z hz using h
  exact ⟨z,hz⟩

/-- At a fixed basis element the lifted double is a negation of itself. -/
theorem wang_lift_stabilizer {σ : J ≃ J} (j : (I →₀ ℤ) →+ wangFixed σ)
    (hj : Function.Injective j)
    (ej : ∀ (g : (ZMod 8)ˣ) a, (j (g • a)).val = g • (j a).val)
    (d : (ZMod 8)ˣ → wangFixed σ) (hd : ∀ g, (d g).val + g • (d g).val = 0)
    (z : (ZMod 8)ˣ → I →₀ ℤ) (hz : ∀ g, j (z g) = d g + d g)
    (g : (ZMod 8)ˣ) (i : I) (hi : g • i = i) : z g i = 0 := by
  have e : z g + g • z g = 0 := by
    apply hj
    rw [map_add, map_zero]
    apply Subtype.ext
    change (j (z g)).val + (j (g • z g)).val = 0
    rw [ej, hz]
    change ((d g).val + (d g).val) + g • ((d g).val + (d g).val) = 0
    rw [smul_add, add_add_add_comm, hd, zero_add]
  have e' := DFunLike.congr_fun e i
  rw [Finsupp.add_apply, Finsupp.comapSMul_apply, inv_smul_eq_iff.mpr hi.symm,
    Finsupp.zero_apply] at e'
  omega

/-- The cocycle defect of the doubled lift lies in twice the first lattice. -/
theorem wang_lift_defect (σ : J ≃ J) (hs : ∀ (g : (ZMod 8)ˣ) i, σ (g • i) = g • σ i)
    (j : (I →₀ ℤ) →+ wangFixed σ) (q : wangFixed σ →+ ZMod 8)
    (hj : Function.Injective j) (hex : ∀ x, q x = 0 ↔ ∃ a, j a = x)
    (ej : ∀ (g : (ZMod 8)ˣ) a, (j (g • a)).val = g • (j a).val)
    (eqv : ∀ (g : (ZMod 8)ˣ) (x y : wangFixed σ), y.val = g • x.val → q y = g.val * q x)
    (d : (ZMod 8)ˣ → wangFixed σ) (hd : ∀ g, q (d g) = wangCocycle g)
    (z : (ZMod 8)ˣ → I →₀ ℤ) (hz : ∀ g, j (z g) = d g + d g)
    (g h : (ZMod 8)ˣ) (i : I) :
    ∃ k : ℤ, z g i + z h (g⁻¹ • i) - z (g*h) i = k+k := by
  obtain ⟨a,ha⟩ := (hex (d g + wangFixedShift σ hs g (d h) - d (g*h))).mp (by
    rw [map_sub, map_add, eqv g _ _ (wangFixedShift_val σ hs g (d h)),
      hd, hd, hd, wangCocycle_add, sub_self])
  have e : z g + g • z h - z (g*h) = a+a := by
    apply hj
    rw [map_sub, map_add, map_add, ha]
    apply Subtype.ext
    change (j (z g)).val + (j (g • z h)).val - (j (z (g*h))).val = _
    rw [ej, hz, hz, hz]
    change ((d g).val + (d g).val) + g • ((d h).val + (d h).val) -
      ((d (g*h)).val + (d (g*h)).val) = ((d g).val + g • (d h).val - (d (g*h)).val) +
        ((d g).val + g • (d h).val - (d (g*h)).val)
    rw [smul_add]
    abel
  refine ⟨a i, ?_⟩
  simpa only [Finsupp.sub_apply, Finsupp.add_apply,Finsupp.comapSMul_apply]
    using DFunLike.congr_fun e i

end NoetherCalogeroMoserAndBrauerObstructions
