import OddTapes
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace OddHilbert

/-- No p-th root of A or 1/B modulo p². A p-th power is either zero or
a unit whose (p-1)-st power is 1. -/
abbrev guard (p A B : ℕ) : Prop :=
  ∀ i ∈ List.range (p*p),
    i^p % (p*p) ≠ A % (p*p) ∧
    (B*i^p) % (p*p) ≠ 1 % (p*p) ∧
    (i^p % (p*p) = 0 % (p*p) ∨ Nat.gcd i (p*p) = 1 ∧ (i^p)^(p-1) % (p*p) = 1 % (p*p))

theorem guard3 : guard 3 3 20 := by decide +kernel
theorem guard5 : guard 5 2 13 := by decide +kernel
theorem guard7 : guard 7 2 5 := by decide +kernel
theorem guard11 : guard 11 2 459 := by decide +kernel

variable {p A B : ℕ}

theorem modular_guard [NeZero (p*p)] (hg : guard p A B) (x : ZMod (p*p)) :
    x^p ≠ A ∧ B*x^p ≠ 1 ∧ (x^p = 0 ∨ IsUnit x ∧ (x^p)^(p-1) = 1) := by
  have h := hg x.val (List.mem_range.mpr x.val_lt)
  simp only [ne_eq, ← ZMod.natCast_eq_natCast_iff', ← Nat.coprime_iff_gcd_eq_one,
    ← ZMod.isUnit_iff_coprime, Nat.cast_pow, Nat.cast_mul, Nat.cast_zero, Nat.cast_one,
    ZMod.natCast_zmod_val] at h
  exact h

theorem scale (x y z t : ZMod (p*p)) (he : x^p = A*y^p + B*z^p) :
    (t*x)^p = A*(t*y)^p + B*(t*z)^p := by
  rw [mul_pow, mul_pow, mul_pow, he]
  ring

theorem chartUnit (hp : p.Prime) (hg : guard p A B)
    {x y z : ZMod (p*p)} (hxy : IsCoprime x y) (he : x^p = A*y^p + B*z^p) :
    IsUnit y := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsLocalRing (ZMod (p*p)) := by rw [← pow_two]; infer_instance
  obtain ⟨u, v, huv⟩ := hxy
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one huv with hu | hv
  · obtain ⟨t, ht⟩ := isUnit_iff_exists_inv'.mp (isUnit_of_mul_isUnit_right hu)
    have hm := scale x y z t he
    rcases (modular_guard hg (t*y)).2.2 with hz | h
    · rw [ht, one_pow, hz, mul_zero, zero_add] at hm
      exact False.elim ((modular_guard hg (t*z)).2.1 hm.symm)
    · exact isUnit_of_mul_isUnit_right h.1
  · exact isUnit_of_mul_isUnit_right hv

/-- The second chart is excluded and the first one satisfies (O2). -/
theorem normalize (hp : p.Prime) (hg : guard p A B)
    {x y z : ZMod (p*p)} (hxy : IsCoprime x y) (he : x^p = A*y^p + B*z^p) :
    IsUnit y ∧ IsUnit z ∧ ∃ i : ℕ, i < p*p ∧ wild p A B i 1 ∧ x = y*i := by
  have : Fact p.Prime := ⟨hp⟩
  have hy := chartUnit hp hg hxy he
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv'.mp hy
  have hm := scale x y z t he
  rw [ht, one_pow, mul_one] at hm
  rcases (modular_guard hg (t*z)).2.2 with hz | ⟨hz, hez⟩
  · rw [hz, mul_zero, add_zero] at hm
    exact False.elim ((modular_guard hg (t*x)).1 hm)
  · refine ⟨hy, isUnit_of_mul_isUnit_right hz, (t*x).val, (t*x).val_lt, ?_, ?_⟩
    · unfold wild
      rw [← ZMod.intCast_eq_intCast_iff']
      simp only [norm, Int.cast_pow, Int.cast_sub, Int.cast_natCast,
         ZMod.natCast_zmod_val, one_pow, mul_one]
      rw [hm, add_sub_cancel_left, mul_pow, hez, mul_one]
    · rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm y t, ht, one_mul]

theorem integral_normalize (hp : p.Prime) (hg : guard p A B)
    {x y z : ℤ} (hxy : IsCoprime x y) (he : x^p - A*y^p = B*z^p) :
    IsUnit (y : ZMod (p*p)) ∧ IsUnit (z : ZMod (p*p)) ∧
      ∃ i : ℕ, i < p*p ∧ wild p A B i 1 ∧ x ≡ y*i [ZMOD ↑(p*p)] := by
  have hh := hxy.map (Int.castRingHom (ZMod (p*p)))
  have hn := congrArg (Int.cast : ℤ → ZMod (p*p)) (sub_eq_iff_eq_add'.mp he)
  push_cast at hn
  obtain ⟨hy, hz, i, hi, hw, hx⟩ := normalize hp hg hh hn
  refine ⟨hy, hz, i, hi, hw, ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast]
  exact hx

#print axioms guard3
#print axioms guard5
#print axioms guard7
#print axioms guard11
#print axioms modular_guard
#print axioms scale
#print axioms chartUnit
#print axioms normalize
#print axioms integral_normalize
end OddHilbert
