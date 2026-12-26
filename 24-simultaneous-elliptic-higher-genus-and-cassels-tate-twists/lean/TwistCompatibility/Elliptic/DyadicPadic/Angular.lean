import TwistCompatibility.Elliptic.DyadicPadic.Steinberg
import TwistCompatibility.Elliptic.Dyadic.Valuation

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (unit_norm norm_one_val)
open TwistCompatibility.Elliptic.Dyadic (digit exactCode exact_power)

local notation "F" => ZMod 2

/-- A depth and odd residue describe the whole corresponding ball. -/
def Rep (v : ℕ) (x : ℚ_[2]) (a : ℤ) : Prop :=
  Odd a ∧ ∃ u : ℤ_[2], red u = a ∧ x = 2^v * (u : ℚ_[2])

variable {i j : ℕ} {x y : ℚ_[2]} {a b : ℤ}

theorem val_cast (a : ℤ) : (a : ZMod 8).val = (a%8).toNat := by
  have h := ZMod.val_intCast (n := 8) a
  change ((a : ZMod 8).val : ℤ) = a%8 at h
  omega

theorem cast_odd (ha : Odd a) : (a : ZMod 8).val%2 = 1 := by
  rw [val_cast]
  have := Int.odd_iff.mp ha
  omega

theorem rep_int (i : ℕ) (ha : Odd a) : Rep i (↑((2:ℤ)^i*a)) a := by
  exact ⟨ha,a,map_intCast _ _,by push_cast; rfl⟩

theorem rep_ne (hx : Rep i x a) : x ≠ 0 := by
  obtain ⟨ha,u,hu,rfl⟩ := hx
  exact mul_ne_zero (pow_ne_zero _ two_ne)
    (norm_ne_zero_iff.mp (by rw [unit_norm (red_odd (by rw [hu]; exact cast_odd ha))]; exact one_ne_zero))

theorem rep_val (hx : Rep i x a) : x.valuation = i := by
  obtain ⟨ha,u,hu,rfl⟩ := hx
  have h := unit_norm (red_odd (a := u) (by rw [hu]; exact cast_odd ha))
  have hn : (u : ℚ_[2]) ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  rw [Padic.valuation_mul (pow_ne_zero _ two_ne) hn,norm_one_val h,add_zero]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Padic.valuation_mul (pow_ne_zero _ two_ne) two_ne,ih,
      show (2:ℚ_[2]).valuation = 1 from Padic.valuation_p, Nat.cast_succ]

theorem rep_digit (hx : Rep i x a) : code (cl2 x) = digit i a := by
  have hv := rep_val hx
  obtain ⟨ha,u,hu,rfl⟩ := hx
  have he : Odd.angular ((2:ℚ_[2])^i * (u : ℚ_[2])) = u := by
    apply Subtype.ext
    change (2:ℚ_[2])^i * (u : ℚ_[2]) / 2^((2:ℚ_[2])^i * (u : ℚ_[2])).valuation = u
    rw [hv,zpow_natCast,mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne)]
  have hc : ∀ z : ZMod 8, (bits z).1.val+2*(bits z).2.val = z.val/2 := by decide +kernel
  simp only [cl2,code,hv,he,hu,hc,Int.cast_natCast,ZMod.val_natCast,val_cast,digit]

theorem rep_exact (hx : Rep i x a) : code (cl2 x) = exactCode (2^i*a) := by
  rw [rep_digit hx,exact_power _ hx.1]

theorem rep_neg (hx : Rep i x a) : Rep i (-x) (-a) := by
  obtain ⟨ha,u,hu,rfl⟩ := hx
  exact ⟨ha.neg,-u,by rw [map_neg,hu,Int.cast_neg],by rw [PadicInt.coe_neg,mul_neg]⟩

theorem rep_mul (hx : Rep i x a) (hy : Rep j y b) : Rep (i+j) (x*y) (a*b) := by
  obtain ⟨ha,u,hu,rfl⟩ := hx
  obtain ⟨hb,v,hv,rfl⟩ := hy
  exact ⟨ha.mul hb,u*v,by rw [map_mul,hu,hv,Int.cast_mul],by rw [PadicInt.coe_mul,pow_add]; ring⟩

theorem rep_four (hx : Rep i x a) : Rep (i+2) (4*x) a := by
  obtain ⟨ha,u,hu,rfl⟩ := hx
  exact ⟨ha,u,hu,by ring⟩

theorem rep_sub (hx : Rep i x a) (hy : Rep j y b) (hn : i ≠ j) :
    Rep (min i j) (x-y) (2^(i-min i j)*a-2^(j-min i j)*b) := by
  obtain ⟨ha,u,hu,rfl⟩ := hx
  obtain ⟨hb,v,hv,rfl⟩ := hy
  refine ⟨?_,2^(i-min i j)*u-2^(j-min i j)*v,?_,?_⟩
  · rcases lt_or_gt_of_ne hn with h|h
    · rw [min_eq_left h.le,Nat.sub_self,pow_zero,one_mul]
      exact ha.sub_even ((even_two.pow_of_ne_zero (by omega : j-i ≠ 0)).mul_right _)
    · rw [min_eq_right h.le,Nat.sub_self,pow_zero,one_mul]
      exact ((even_two.pow_of_ne_zero (by omega : i-j ≠ 0)).mul_right _).sub_odd hb
  · rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_ofNat,hu,hv]
    push_cast
    rfl
  rw [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_pow]
  change (2:ℚ_[2])^i * u - 2^j * v =
    2^min i j * (2^(i-min i j)*u - 2^(j-min i j)*v)
  rw [mul_sub,← mul_assoc,← mul_assoc,← pow_add,← pow_add,
    Nat.add_sub_of_le (Nat.min_le_left _ _),Nat.add_sub_of_le (Nat.min_le_right _ _)]

theorem sub_exact (hx : Rep i x a) (hy : Rep j y b) (hn : i ≠ j) :
    code (cl2 (x-y)) = exactCode (2^i*a - 2^j*b) := by
  rw [rep_digit (rep_sub hx hy hn),Dyadic.exact_difference hx.1 hy.1 hn]

end TwistCompatibility.Elliptic.DyadicPadic
