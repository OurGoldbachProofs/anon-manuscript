import TwistCompatibility.Elliptic.DyadicPadic.SquareClasses
import TwistCompatibility.Elliptic.Descent

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (angular unit_norm angular_nonzero)
local notation "F" => ZMod 2

/-- Exponent of the sign. The two basis coordinates of the odd part are
the low bit and the sum of both bits, for the basis (-1,5). -/
def hilbert2 (a b : Cl2) : F :=
  a.2.1*b.2.1 + (a.2.1+a.2.2)*b.1 + (b.2.1+b.2.2)*a.1

theorem hilbert_code (a b : Cl2) :
    (hilbert2 a b).val = Descent.hilbert 2 (code a) (code b) := by
  revert a b
  decide +kernel

theorem symm (a b : Cl2) : hilbert2 a b = hilbert2 b a := by
  simp only [hilbert2]
  ring

theorem signed_diag (a b : Cl2) :
    hilbert2 a ((0,1,1)+b+a) = hilbert2 a b := by
  revert a b
  decide +kernel

theorem cl_div {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    cl2 (x/y) = cl2 x + cl2 y := by
  have t := cl_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at t
  rw [t,add_assoc,twice,add_zero]

theorem cl_neg {x : ℚ_[2]} (hx : x ≠ 0) :
    cl2 (-x) = (0,1,1) + cl2 x := by
  rw [← mn,← cl_mul (neg_ne_zero.mpr one_ne_zero) hx,neg_one_mul]

theorem factor (x : ℚ_[2]) :
    (2 : ℚ_[2])^x.valuation * (angular x : ℚ_[2]) = x := by
  change (2 : ℚ_[2])^x.valuation * (x/2^x.valuation) = x
  exact mul_div_cancel₀ _ (zpow_ne_zero _ two_ne)

theorem small_exp {x : ℚ_[2]} (hx : x ≠ 0) (hs : ‖x‖ < 1) :
    ∃ n : ℕ, 0 < n ∧ x.valuation = n := by
  have hp : 0 < x.valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation hx, ← zpow_zero (↑(2:ℕ):ℝ),
      zpow_lt_zpow_iff_right₀ (by norm_num : 1 < (↑(2:ℕ):ℝ)),neg_lt_zero] at hs
    exact hs
  exact ⟨x.valuation.toNat,by omega,by omega⟩

theorem digit_test (n : ℕ) (hn : 0 < n) (a : ZMod 8) (ha : a.val%2 = 1) :
    (1 - 2^n*a : ZMod 8).val%2 = 1 ∧
    hilbert2 (n,bits a) (0,bits (1 - 2^n*a)) = 0 := by
  by_cases h : n < 3
  · interval_cases n <;> revert a <;> decide +kernel
  have h0 : (2 : ZMod 8)^n = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [pow_add,show (2:ZMod 8)^3 = 0 by decide,zero_mul]
  rw [h0,zero_mul,sub_zero]
  exact ⟨rfl,(by decide +kernel : ∀ w : Cl2, hilbert2 w (0,bits 1) = 0) _⟩

theorem small_symbol {x : ℚ_[2]} (hx : x ≠ 0) (hs : ‖x‖ < 1) :
    hilbert2 (cl2 x) (cl2 (1-x)) = 0 := by
  obtain ⟨n,hn,hv⟩ := small_exp hx hs
  have he : (1-x) = ((1-(2:ℤ_[2])^n * angular x : ℤ_[2]) : ℚ_[2]) := by
    have ht := factor x
    rw [hv,zpow_natCast] at ht
    push_cast
    exact congrArg (1 - ·) ht.symm
  have r : red (1-2^n*angular x) = 1-2^n*red (angular x) := by
    rw [map_sub,map_one,map_mul,map_pow,map_ofNat]
  obtain ⟨ho,hc⟩ := digit_test n hn _ (angular_odd hx)
  rw [he,cl_unit (by rw [r]; exact ho),r,cl2,hv,Int.cast_natCast]
  exact hc

theorem units_close {x : ℚ_[2]} (hx : ‖x‖ = 1) : ‖1-x‖ < 1 := by
  let u : ℤ_[2] := ⟨x,hx.le⟩
  have hu : PadicInt.toZMod u ≠ 0 := by
    rw [Ne,Mixed.Isogeny.small_iff,PadicInt.norm_def]
    exact hx.not_lt
  have h1 := (by decide +kernel : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hu
  have h : ‖1-u‖ < 1 := by
    rw [← Mixed.Isogeny.small_iff,map_sub,map_one,h1,sub_self]
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_one] at h
  exact h

theorem steinberg {x : ℚ_[2]} (hx : x ≠ 0) (hx' : x ≠ 1) :
    hilbert2 (cl2 x) (cl2 (1-x)) = 0 := by
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · exact small_symbol hx h
  · have ht := small_symbol (sub_ne_zero.mpr hx'.symm) (units_close h)
    rw [sub_sub_cancel,symm] at ht
    exact ht
  have hq : ‖1/x‖ < 1 := by
    rw [norm_div,norm_one]
    exact (div_lt_one (norm_pos_iff.mpr hx)).mpr h
  have ht := small_symbol (div_ne_zero one_ne_zero hx) hq
  rw [show 1-1/x = -(1-x)/x by field_simp; ring,
    cl_div one_ne_zero hx,cl_square one_ne_zero IsSquare.one,zero_add,
    cl_div (neg_ne_zero.mpr (sub_ne_zero.mpr hx'.symm)) hx,
    cl_neg (sub_ne_zero.mpr hx'.symm),signed_diag] at ht
  exact ht

end TwistCompatibility.Elliptic.DyadicPadic
