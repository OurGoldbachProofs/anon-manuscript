import TwistCompatibility.Genus2.DyadicH.OddFacts

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.OddDisk

open Elliptic.DyadicPadic
open PadicGeneral (centered Separated)
local notation "R" => ZMod 8
variable {x h : ℚ_[2]} {n k m : ℕ} {u w : ℤ_[2]}

def shift (k : ℕ) (u : ℤ_[2]) : ℚ_[2] := 1+2^k*(u : ℚ_[2])

theorem split_depth (s : Separated h) (hv : FourDivides (h-1)) :
    ∃ (k : ℕ) (u : ℤ_[2]), 2 ≤ k ∧ (red u).val%2 = 1 ∧ h = shift k u := by
  have hn := sub_ne_zero.mpr s.right
  have hl : 2 ≤ (h-1).valuation := by
    have ht : ‖h-1‖ ≤ (2:ℝ)^(-2:ℤ) := by
      obtain ⟨v,hv⟩ := hv
      rw [hv,show (4:ℚ_[2]) = (↑(2:ℕ):ℚ_[2])^2 by norm_num,norm_mul,Padic.norm_p_pow]
      simpa using (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one v)
        (by positivity : 0 ≤ (2:ℝ)^(-2:ℤ)))
    rw [Padic.norm_eq_zpow_neg_valuation hn,Nat.cast_ofNat,
      zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)] at ht
    omega
  refine ⟨(h-1).valuation.toNat,Elliptic.Odd.angular (h-1),by omega,angular_odd hn,?_⟩
  have he := factor (h-1)
  rw [← Int.toNat_of_nonneg (by omega : 0 ≤ (h-1).valuation),zpow_natCast] at he
  rw [shift,he]
  ring

theorem power_class (n : ℕ) : cl2 (2^n) = ((n : ZMod 2),0,0) := by
  induction n with
  | zero =>
    rw [pow_zero,cl_square one_ne_zero IsSquare.one,Nat.cast_zero]
    rfl
  | succ n ih =>
    rw [pow_succ,cl_mul (pow_ne_zero _ two_ne) two_ne,ih,cl_two]
    simp [twoClass]

theorem scaled (v : ℤ_[2]) (he : x = 2^n*(v : ℚ_[2])) (ho : (red v).val%2 = 1) :
    cl2 x = digit n (red v) := by
  have hn := Elliptic.Odd.nonzero_norm (Elliptic.Odd.unit_norm (red_odd ho))
  rw [he,cl_mul (pow_ne_zero _ two_ne) hn,cl_unit ho,power_class]
  simp [digit]

theorem pow_even (hn : 0 < n) : ((2 : R)^n).val%2 = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  exact (by decide +kernel : ∀ a : R, (a*2).val%2 = 0) _

theorem shifted (hk : 0 < k) (u : ℤ_[2]) : cl2 (shift k u) = unit (1+2^k*red u) := by
  have H := cl_unit (a := 1+2^k*u) (by
    rw [map_add,map_one,map_mul,map_pow,map_ofNat]
    exact (by decide +kernel : ∀ a b : R, a.val%2 = 0 → (1+a*b).val%2 = 1) _ _ (pow_even hk))
  rw [map_add,map_one,map_mul,map_pow,map_ofNat] at H
  push_cast at H
  exact H

theorem double_shift (hk : 2 ≤ k) (u : ℤ_[2]) :
    cl2 (1+shift k u) = digit 1 (1+2^(k-1)*red u) := by
  let v : ℤ_[2] := 1+2^(k-1)*u
  have he : red v = 1+2^(k-1)*red u := by
    unfold v
    rw [map_add,map_one,map_mul,map_pow,map_ofNat]
  rw [← he]
  apply scaled
  · unfold v shift
    push_cast
    rw [show ((2:ℤ_[2]):ℚ_[2]) = 2 from rfl]
    rw [show (2:ℚ_[2])^k = 2 * 2^(k-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    ring
  rw [he]
  exact (by decide +kernel : ∀ a b : R, a.val%2 = 0 → (1+a*b).val%2 = 1) _ _
    (pow_even (by omega))

theorem sum_shift (hk : 2 ≤ k) (hm : 2 ≤ m) (u w : ℤ_[2]) :
    cl2 (shift m w + shift k u) = digit 1 (1+2^(m-1)*red w+2^(k-1)*red u) := by
  let v : ℤ_[2] := 1+2^(m-1)*w+2^(k-1)*u
  have he : red v = 1+2^(m-1)*red w+2^(k-1)*red u := by
    unfold v
    simp only [map_add,map_one,map_mul,map_pow,map_ofNat]
  rw [← he]
  apply scaled
  · unfold v shift
    push_cast
    rw [show ((2:ℤ_[2]):ℚ_[2]) = 2 from rfl]
    rw [show (2:ℚ_[2])^k = 2 * 2^(k-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)],
      show (2:ℚ_[2])^m = 2 * 2^(m-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    ring
  rw [he]
  exact (by decide +kernel : ∀ a b c d : R, a.val%2 = 0 → c.val%2 = 0 →
    (1+a*b+c*d).val%2 = 1) _ _ _ _ (pow_even (by omega)) (pow_even (by omega))

theorem difference (hu : (red u).val%2 = 1) (hw : (red w).val%2 = 1) (hne : m ≠ k) :
    cl2 (shift m w - shift k u) =
      digit (min m k) (2^(m-min m k)*red w - 2^(k-min m k)*red u) := by
  let v : ℤ_[2] := 2^(m-min m k)*w - 2^(k-min m k)*u
  have he : red v = 2^(m-min m k)*red w - 2^(k-min m k)*red u := by
    unfold v
    simp only [map_sub,map_mul,map_pow,map_ofNat]
  rw [← he]
  apply scaled
  · unfold v shift
    push_cast
    rw [show ((2:ℤ_[2]):ℚ_[2]) = 2 from rfl]
    rw [mul_sub,← mul_assoc,← mul_assoc,← pow_add,← pow_add,
      Nat.add_sub_of_le (Nat.min_le_left _ _),Nat.add_sub_of_le (Nat.min_le_right _ _)]
    ring
  rw [he]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,Nat.sub_self,pow_zero,one_mul]
    exact (by decide +kernel : ∀ a b c : R, a.val%2 = 1 → b.val%2 = 0 →
      (a-b*c).val%2 = 1) _ _ _ hw (pow_even (by omega))
  rw [min_eq_right h.le,Nat.sub_self,pow_zero,one_mul]
  exact (by decide +kernel : ∀ a b c : R, a.val%2 = 0 → c.val%2 = 1 →
    (a*b-c).val%2 = 1) _ _ _ (pow_even (by omega)) hu

theorem raw_value (hk : 2 ≤ k) (hm : 2 ≤ m) (hu : (red u).val%2 = 1)
    (hw : (red w).val%2 = 1) (hne : m ≠ k) (i : Fin 5) :
    raw k m (red u) (red w) i = cl2 (shift m w - centered (shift k u) i) := by
  have hs : cl2 (shift m w - 1) = digit m (red w) :=
    scaled _ (by rw [shift,add_sub_cancel_left]) hw
  fin_cases i
  · change _ = cl2 (shift m w - -shift k u)
    rw [sub_neg_eq_add,sum_shift hk hm]
    rfl
  · change _ = cl2 (shift m w - -1)
    rw [sub_neg_eq_add,add_comm,double_shift hm]
    rfl
  · change _ = cl2 (shift m w - 0)
    rw [sub_zero,shifted (by omega : 0 < m)]
    rfl
  · exact hs.symm
  exact (difference hu hw hne).symm

end TwistCompatibility.Genus2.DyadicH.OddDisk
