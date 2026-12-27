import ListEdgeColoringPfaffianAndBurnsideSystems.LecClassEncode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers


variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem unit_pow_odd (ho : Odd p) (u : ℤˣ) : u ^ p = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_pow _
  exact ho.neg_one_pow

theorem addLeft_sign (ho : Odd p) (x : F p) :
    Equiv.Perm.sign (Equiv.addLeft x) = 1 := by
  have hp (n : ℕ) : (Equiv.addLeft x : Equiv.Perm (F p)) ^ n = Equiv.addLeft (n • x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, succ_nsmul, Equiv.addLeft_add]
  rw [← unit_pow_odd ho (Equiv.Perm.sign (Equiv.addLeft x)), ← map_pow, hp, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  simp

theorem shift_sign (ho : Odd p) (x y : F p) : Equiv.Perm.sign (shift x y) = 1 := by
  rw [shift, Equiv.Perm.sign_sumCongr, addLeft_sign ho, addLeft_sign ho, one_mul]

theorem mix_sign (σ : FixedZero p) (f : Starter p) :
    Equiv.Perm.sign (mix σ f) = Equiv.Perm.sign f.val * Equiv.Perm.sign σ.val :=
  Equiv.Perm.sign_sumCongr _ _

theorem exchange_sign : Equiv.Perm.sign (exchange p) = -1 :=
  Equiv.Perm.sign_swap (by simp)

variable (ho : Odd p) (σ : FixedZero p) (d t : F p) (f g : Starter p)

include ho in
theorem leftRow_sign (x : F p) :
    Equiv.Perm.sign (leftRow σ d t f x) =
      (-1) * (Equiv.Perm.sign f.val * Equiv.Perm.sign σ.val) := by
  simp only [leftRow, Equiv.Perm.sign_trans, shift_sign ho, exchange_sign, mix_sign,
    one_mul, mul_one]

include ho in
theorem rightRow_sign (x : F p) :
    Equiv.Perm.sign (rightRow σ d t g x) =
      (-1) * ((Equiv.Perm.sign g.val * Equiv.Perm.sign σ.val) *
        Equiv.Perm.sign (reverseLayers p)) := by
  simp only [rightRow, Equiv.Perm.sign_trans, shift_sign ho, exchange_sign, mix_sign,
    one_mul, mul_one]

include ho in
/-- Fixed colors and the exceptional exchange each contribute twice. -/
theorem paired_rows_sign (x : F p) :
    Equiv.Perm.sign (leftRow σ d t f x) * Equiv.Perm.sign (rightRow σ d t g x) =
      Equiv.Perm.sign (reverseLayers p) * Equiv.Perm.sign f.val * Equiv.Perm.sign g.val := by
  rw [leftRow_sign ho, rightRow_sign ho]
  calc
    _ = (Equiv.Perm.sign (reverseLayers p) * Equiv.Perm.sign f.val * Equiv.Perm.sign g.val) *
        ((-1 : ℤˣ) * (-1)) * (Equiv.Perm.sign σ.val * Equiv.Perm.sign σ.val) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]

end Lec.Layers

