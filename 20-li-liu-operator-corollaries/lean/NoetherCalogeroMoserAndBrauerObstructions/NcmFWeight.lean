import NoetherCalogeroMoserAndBrauerObstructions.NcmFSemi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IsCyclotomicExtension

variable (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L]

theorem weight_exists {x : RationalField L 8} (hx : Semi L x) :
    ∃ i : ZMod 8, rotation L 8 x = algebraMap L _ (eigenvalue L i) * x := by
  obtain ⟨h, a, ha⟩ := hx
  obtain ⟨i, hi, hpow⟩ := (zeta_spec 8 ℚ L).eq_pow_of_pow_eq_one (eigenvalue_eighth L x a h ha)
  refine ⟨(i : ZMod 8), ?_⟩
  rw [ha, eigenvalue, ZMod.val_natCast, Nat.mod_eq_of_lt hi, hpow]

/-- The exponent of the eigenvalue. Its use on an eigenvector always
carries a nonvanishing witness. -/
def weight (x : RationalField L 8) : ZMod 8 := by
  classical
  exact if h : Semi L x then (weight_exists L h).choose else 0

theorem weight_spec {x : RationalField L 8} (hx : Semi L x) :
    rotation L 8 x = algebraMap L _ (eigenvalue L (weight L x)) * x := by
  classical
  rw [weight, dite_eq_left hx]
  exact (weight_exists L hx).choose_spec

theorem weight_unique {x : RationalField L 8} (hx : x ≠ 0) (i : ZMod 8)
    (h : rotation L 8 x = algebraMap L _ (eigenvalue L i) * x) :
    weight L x = i := by
  have h' := weight_spec L (x := x) ⟨hx, _, h⟩
  exact eigenvalue_injective L ((algebraMap L (RationalField L 8)).injective
    (mul_right_cancel₀ hx (h'.symm.trans h)))

theorem weight_mul {x y : RationalField L 8} (hx : Semi L x) (hy : Semi L y) :
    weight L (x*y) = weight L x + weight L y := by
  apply weight_unique L (mul_ne_zero hx.1 hy.1)
  rw [map_mul, weight_spec L hx, weight_spec L hy, eigenvalue_add, map_mul, mul_mul_mul_comm]

theorem weight_zero_iff {x : RationalField L 8} (hx : Semi L x) :
    weight L x = 0 ↔ x ∈ regularField L 8 := by
  rw [rotate_regular_iff]
  constructor
  · intro h; rw [weight_spec L hx, h, eigenvalue_zero, map_one, one_mul]
  · intro h
    apply weight_unique L hx.1
    rw [eigenvalue_zero, map_one, one_mul, h]

theorem weight_scalar {a : L} (ha : a ≠ 0) :
    weight L (algebraMap L (RationalField L 8) a) = 0 :=
  (weight_zero_iff L (semi_scalar L ha)).mpr ((regularField L 8).algebraMap_mem a)

theorem weight_scalar_mul {a : L} (ha : a ≠ 0) {x : RationalField L 8} (hx : Semi L x) :
    weight L (algebraMap L _ a * x) = weight L x := by
  rw [weight_mul L (semi_scalar L ha) hx, weight_scalar L ha, zero_add]

theorem weight_surjective (i : ZMod 8) : ∃ x, Semi L x ∧ weight L x = i := by
  let j : Fin 8 := ⟨i.val, i.val_lt⟩
  let z := zeta 8 ℚ L
  let f := algebraMap L (RationalField L 8)
  let x := frequency (f z) (coordinate L 8) j
  have hx : x ≠ 0 := frequency_ne_zero (independentCoordinate L 8).linearIndependent z j
  have hr : rotation L 8 x = f (eigenvalue L i) * x := by
    rw [eigenvalue, map_pow]
    exact rotateFrequency ((zeta_spec 8 ℚ L).map_of_injective f.injective)
      ((rotation L 8).commutes z) (rotateCoordinate L 8) j
  exact ⟨x, ⟨hx, _, hr⟩, weight_unique L hx i hr⟩

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
