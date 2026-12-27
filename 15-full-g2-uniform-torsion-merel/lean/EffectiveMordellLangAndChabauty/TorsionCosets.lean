module

public import EffectiveMordellLangAndChabauty.TorsionOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

/-- Every nonzero integral power is surjective on the complex torus. -/
theorem rootInTorus (z : ℂˣ) {b : ℤ} (hb : b ≠ 0) : ∃ y : ℂˣ, y^b = z := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z.val (Int.natAbs_pos.mpr hb)
  have h : u ≠ 0 := (pow_ne_zero_iff (Int.natAbs_ne_zero.mpr hb)).mp
    (hu.symm ▸ z.ne_zero)
  let y := Units.mk0 u h
  have he : y^b.natAbs = z := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hu)
  rcases Int.natAbs_eq_iff.mp (rfl : b.natAbs = b.natAbs) with h'|h'
  · exact ⟨y, by rw [h', zpow_natCast]; exact he⟩
  · exact ⟨y⁻¹, by rw [h', zpow_neg, zpow_natCast, inv_pow, inv_inv]; exact he⟩

theorem liftOrder {x : ℂˣ} {a : ℤ} {n : ℕ} (h : (x^a)^n = 1) :
    x^(n*a.natAbs) = 1 := by
  rw [pow_mul]
  exact naturalOrder (by rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]; exact h)

theorem cosetFiber {ζ : ℂˣ} {n : ℕ} (hn : n ≠ 0) (hz : ζ^n = 1)
    (a b : ℤ) (hb : b ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    ∃ x y : ℂˣ, character x y a b = ζ ∧ orderOf x = m ∧
      ∃ k : ℕ, k ≠ 0 ∧ x^k = 1 ∧ y^k = 1 := by
  have prim := Complex.isPrimitiveRoot_exp m hm
  let x := Units.mk0 _ (prim.ne_zero hm)
  have px : IsPrimitiveRoot x m := IsPrimitiveRoot.coe_units_iff.mp prim
  obtain ⟨y,hy⟩ := rootInTorus (ζ / x^a) hb
  have hx : x^(n*m) = 1 := by rw [mul_comm, pow_mul, px.pow_eq_one, one_pow]
  refine ⟨x,y,by rw [character,hy,mul_div_cancel],px.eq_orderOf.symm,
    n*m*b.natAbs, mul_ne_zero (mul_ne_zero hn hm) (Int.natAbs_ne_zero.mpr hb),
    by rw [pow_mul,hx,one_pow],liftOrder ?_⟩
  rw [hy, div_pow, pow_mul ζ, hz, one_pow, ← zpow_natCast (x^a),
    ← zpow_mul, zpow_mul', zpow_natCast, hx, one_zpow, div_one]

theorem infiniteBinomial {ζ : ℂˣ} {n : ℕ} (hn : n ≠ 0) (hz : ζ^n = 1)
    {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {P : ℂˣ × ℂˣ | character P.1 P.2 a b = ζ ∧
      ∃ k : ℕ, k ≠ 0 ∧ P.1^k = 1 ∧ P.2^k = 1}.Infinite := by
  intro hf
  let size (P : ℂˣ × ℂˣ) := orderOf P.1 + orderOf P.2
  obtain ⟨m,hm⟩ := (hf.image size).bddAbove
  rcases hab with ha|hb
  · obtain ⟨x,y,he,ho, k,hk,hx,hy⟩ := cosetFiber hn hz b a ha (m+1) (by omega)
    have e : character y x a b = ζ := by rwa [character, mul_comm]
    have h : orderOf y + orderOf x ≤ m := hm ⟨(y,x),⟨e,k,hk,hy,hx⟩,rfl⟩
    omega
  · obtain ⟨x,y,he,ho,h⟩ := cosetFiber hn hz a b hb (m+1) (by omega)
    have h' : orderOf x + orderOf y ≤ m := hm ⟨(x,y),⟨he,h⟩,rfl⟩
    omega

#print axioms rootInTorus
#print axioms liftOrder
#print axioms cosetFiber
#print axioms infiniteBinomial

end EffectiveMordellLangAndChabauty
