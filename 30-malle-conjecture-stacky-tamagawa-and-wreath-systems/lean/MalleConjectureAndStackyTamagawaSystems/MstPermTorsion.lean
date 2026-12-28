import MalleConjectureAndStackyTamagawaSystems.MstPermCyclic
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {n p : ℕ} [NeZero n] [Fact p.Prime]

/-- The canonical generator of the order-p subgroup is the class of n/p. -/
def cyclicTorsion (n p : ℕ) (t : ZMod p) : ZMod n :=
  ((n / p * t.val : ℕ) : ZMod n)

omit [NeZero n] in
theorem cyclicTorsion_cast (hd : p ∣ n) (k : ℕ) :
    cyclicTorsion n p k = ((n / p * k : ℕ) : ZMod n) := by
  rw [cyclicTorsion, ZMod.natCast_eq_natCast_iff]
  have he : (↑k : ZMod p).val ≡ k [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simpa only [Nat.div_mul_cancel hd] using he.mul_left' (n / p)

theorem cyclicTorsion_injective (hd : p ∣ n) :
    Function.Injective (cyclicTorsion n p) := by
  intro a b he
  have hp : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (NeZero.pos p)
  rw [cyclicTorsion, cyclicTorsion, ZMod.natCast_eq_natCast_iff] at he
  have hab : a.val ≡ b.val [MOD p] := by
    apply Nat.ModEq.mul_left_cancel' hp.ne'
    simpa only [Nat.div_mul_cancel hd]
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hab
  exact hab

theorem cyclicTorsion_zero (n p : ℕ) : cyclicTorsion n p 0 = 0 := by
  simp [cyclicTorsion]

omit [NeZero n] in
theorem cyclicTorsion_smul (hd : p ∣ n) (k : ℕ) (a : ZMod p) :
    k • cyclicTorsion n p a = cyclicTorsion n p (k • a) := by
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, (v : ZMod p) = a := ⟨_, ZMod.natCast_zmod_val a⟩
  rw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, cyclicTorsion_cast hd,
    cyclicTorsion_cast hd, ← Nat.cast_mul, Nat.mul_left_comm]

theorem cyclicTorsion_range (hd : p ∣ n) (a : ZMod n) :
    p • a = 0 ↔ ∃ t : ZMod p, cyclicTorsion n p t = a := by
  constructor
  · intro ha
    have hdv : n ∣ p * a.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact ha
    have hv : n / p ∣ a.val := by
      apply Nat.dvd_of_mul_dvd_mul_left (NeZero.pos p)
      rw [Nat.mul_div_cancel' hd]
      exact hdv
    obtain ⟨k, hk⟩ := hv
    exact ⟨k, by rw [cyclicTorsion_cast hd, ← hk, ZMod.natCast_zmod_val]⟩
  · rintro ⟨t, rfl⟩
    rw [cyclicTorsion_smul hd, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      cyclicTorsion_zero]

theorem cyclicTorsion_unit_order (hd : p ∣ n) (u : (ZMod p)ˣ) :
    addOrderOf (cyclicTorsion n p u) = p := by
  have ha := (cyclicTorsion_range hd _).mpr ⟨u.val, rfl⟩
  have hp := Fact.out (p := p.Prime)
  have hn : cyclicTorsion n p u ≠ 0 := fun e =>
    u.ne_zero (cyclicTorsion_injective hd (e.trans (cyclicTorsion_zero _ _).symm))
  exact (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha)).resolve_left
    (Nat.ne_of_gt (translation_order_ge_two hn))

theorem cyclicTorsion_units (hd : p ∣ n) {a : ZMod n} (ha : addOrderOf a = p) :
    ∃ u : (ZMod p)ˣ, cyclicTorsion n p u = a := by
  have hp := Fact.out (p := p.Prime)
  have hzero : p • a = 0 := ha ▸ addOrderOf_nsmul_eq_zero a
  obtain ⟨t, ht⟩ := (cyclicTorsion_range hd a).mp hzero
  have hn : t ≠ 0 := by
    intro h
    rw [h, cyclicTorsion_zero] at ht
    rw [← ht, addOrderOf_zero] at ha
    exact hp.ne_one ha.symm
  exact ⟨Units.mk0 t hn, ht⟩

end MalleConjectureAndStackyTamagawaSystems
