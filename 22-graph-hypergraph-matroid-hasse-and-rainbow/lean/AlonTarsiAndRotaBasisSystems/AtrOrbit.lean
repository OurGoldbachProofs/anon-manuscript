import AlonTarsiAndRotaBasisSystems.AtrShears

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr.Shears

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- A normalized orthomorphism with prescribed permutation sign. -/
abbrev Sector (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Fintype A]
    [DecidableEq A] (u : ℤˣ) :=
  {f : Equiv.Perm (Plane p A) // f 0 = 0 ∧ Function.Injective (diff f) ∧ Equiv.Perm.sign f = u}

variable {u : ℤˣ}

def twist (z : Sector p A u) : Sector p A u := by
  let S := shear p A
  refine ⟨S * z.val * S⁻¹, ?_, ?_, ?_⟩
  · have hz : S⁻¹ 0 = 0 := S.symm_apply_eq.mpr shear_zero.symm
    rw [Equiv.Perm.mul_apply, hz, Equiv.Perm.mul_apply, z.property.1, shear_zero]
  · have e (x : Plane p A) :
        diff (S * z.val * S⁻¹) x = S (diff z.val (S⁻¹ x)) := by
      rw [diff, diff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shear_sub]
      simp [S]
    intro x y h
    rw [e, e] at h
    exact (S⁻¹).injective (z.property.2.1 (S.injective h))
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, z.property.2.2]

theorem twist_cycle : (twist (p := p) (A := A) (u := u))^[p] = id := by
  funext z
  let S := shear p A
  have h (k : ℕ) : (twist^[k] z).val = S ^ k * z.val * (S ^ k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change S * (twist^[k] z).val * S⁻¹ = _
      rw [ih, pow_succ', mul_inv_rev]
      simp only [mul_assoc]
  apply Subtype.ext
  rw [h, period]
  simp

abbrev Fixed (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Fintype A]
    [DecidableEq A] (u : ℤˣ) := Function.fixedPoints (twist (p := p) (A := A) (u := u))

theorem commute_fixed (z : Fixed p A u) : Function.Commute z.val.val (shear p A) := by
  let S := shear p A
  have he : S * z.val.val * S⁻¹ = z.val.val :=
    congrArg Subtype.val (show twist z.val = z.val from z.property)
  have hm : S * z.val.val = z.val.val * S := mul_inv_eq_iff_eq_mul.mp he
  exact fun x => DFunLike.congr_fun hm.symm x

def roll (hp : Odd p) (z : Fixed p A u) : Fixed p A u := by
  let S := shear p A
  have hc := commute_fixed z
  refine ⟨⟨z.val.val * S, ?_, slide z.val.property.2.1 hc, ?_⟩, ?_⟩
  · rw [Equiv.Perm.mul_apply, shear_zero, z.val.property.1]
  · rw [map_mul, shear_sign hp, mul_one, z.val.property.2.2]
  · apply Subtype.ext
    change S * (z.val.val * S) * S⁻¹ = z.val.val * S
    rw [← mul_assoc, mul_inv_cancel_right]
    exact Equiv.ext fun x => (hc x).symm

theorem roll_cycle (hp : Odd p) : (roll (A := A) (u := u) hp)^[p] = id := by
  funext z
  have h (k : ℕ) : ((roll hp)^[k] z).val.val = z.val.val * shear p A ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((roll hp)^[k] z).val.val * shear p A = _
      rw [ih, pow_succ, mul_assoc]
  apply Subtype.ext
  apply Subtype.ext
  rw [h, period, mul_one]
  rfl

theorem roll_free (hp : Odd p) (z : Fixed p A u) : roll hp z ≠ z := by
  intro he
  have h : z.val.val * shear p A = z.val.val :=
    congrArg (fun a : Fixed p A u => a.val.val) he
  have hh : shear p A = 1 := mul_left_cancel (h.trans (mul_one _).symm)
  have hw := DFunLike.congr_fun hh (0,1,0)
  simp [shear] at hw

/-- Conjugation removes all but the commuting maps modulo p. Right translation
by the same shear acts freely on that remainder and preserves each sign. -/
theorem sector_divisible (hp : Odd p) (W : Type*) [AddCommGroup W]
    [Fintype W] [DecidableEq W] (s : ℤˣ) :
    p ∣ Nat.card (Sector p W s) := by
  classical
  let : Fintype (Sector p W s) := Fintype.ofFinite _
  have h1 := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1)
    (f := twist (A := W) (u := s)) (by rw [pow_one]; exact twist_cycle)
  have h2 := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1)
    (f := roll (A := W) (u := s) hp) (by rw [pow_one]; exact roll_cycle hp)
  have he : IsEmpty (Function.fixedPoints (roll (A := W) (u := s) hp)) :=
    ⟨fun z => roll_free hp z.val z.property⟩
  simp only [← Nat.card_eq_fintype_card] at h1 h2
  apply (h1.dvd_iff (dvd_refl p)).mpr
  apply (h2.dvd_iff (dvd_refl p)).mpr
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr he]
  exact dvd_zero _

noncomputable def signed (p : ℕ) [Fact p.Prime] (W : Type*) [AddCommGroup W]
    [Fintype W] [DecidableEq W] : ℤ :=
  (Nat.card (Sector p W 1) : ℤ) - Nat.card (Sector p W (-1))

theorem signed_zero (hp : Odd p) (W : Type*) [AddCommGroup W] [Fintype W] [DecidableEq W] :
    (signed p W : ZMod p) = 0 := by
  rw [signed, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (sector_divisible hp W 1),
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr (sector_divisible hp W (-1)), sub_zero]

end Atr.Shears
