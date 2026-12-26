import TwistCompatibility.Genus2.DyadicH.Points
import TwistCompatibility.Genus2.PadicGeneral.TreeShort

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.Sampling

open Elliptic.DyadicPadic
open Elliptic.Odd (angular unit_norm nonzero_norm)
open scoped Classical
variable {r : Fin 5 → ℚ_[2]} {d x y : ℚ_[2]} {z : Five}

theorem small_iff (u : ℤ_[2]) : ‖u‖ ≤ (2:ℝ)^(-3:ℤ) ↔ red u = 0 := by
  rw [red,← RingHom.mem_ker,PadicInt.ker_toZModPow,← PadicInt.norm_le_pow_iff_mem_span_pow]
  rfl

theorem perturb (hx : x ≠ 0) (he : ‖y‖ ≤ ‖x‖ * (2:ℝ)^(-3:ℤ)) :
    cl2 (x-y) = cl2 x := by
  have ht : ‖y/x‖ ≤ (2:ℝ)^(-3:ℤ) := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hx),mul_comm]
    exact he
  let u : ℤ_[2] := ⟨y/x,ht.trans (by norm_num)⟩
  have hu : red u = 0 := (small_iff u).mp ht
  have hr : red (1-u) = 1 := by rw [map_sub,map_one,hu,sub_zero]
  have hn : ((1-u : ℤ_[2]) : ℚ_[2]) ≠ 0 :=
    nonzero_norm (unit_norm (red_odd (by rw [hr]; decide)))
  have h : x-y = x*((1-u : ℤ_[2]) : ℚ_[2]) := by
    change x-y = x*(1-y/x)
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hx]
  rw [h,cl_mul hx hn,cl_square hn (lift_eight _ hr),add_zero]

theorem dominates (hx : x ≠ 0) (hy : y ≠ 0) (h : x.valuation+3 ≤ y.valuation) :
    cl2 (x-y) = cl2 x := by
  apply perturb hx
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy,Nat.cast_ofNat,
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mpr (by omega)

theorem small_left (hx : x ≠ 0) (hy : y ≠ 0) (h : y.valuation+3 ≤ x.valuation) :
    cl2 (x-y) = cl2 (-y) := by
  rw [show x-y = -y - -x by ring]
  have hn (a : ℚ_[2]) (ha : a ≠ 0) : (-a).valuation = a.valuation := by
    have he := norm_neg a
    rw [Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr ha),
      Padic.norm_eq_zpow_neg_valuation ha,Nat.cast_ofNat] at he
    exact neg_injective ((zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective he)
  exact dominates (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx) (by rw [hn _ hy,hn _ hx]; exact h)

def units : Finset (ZMod 8) := {1,3,5,7}
def digit (m : ℤ) (b : ZMod 8) := (2 : ℚ_[2]) ^ m * b.val

theorem representative (hx : x ≠ 0) :
    ∃ b ∈ units, ‖x - digit x.valuation b‖ ≤ ‖x‖ * (2:ℝ)^(-3:ℤ) ∧
      ‖(b.val : ℚ_[2])‖ = 1 := by
  let b := red (angular x)
  have hb : b.val % 2 = 1 := angular_odd hx
  have ht : red (b.val : ℤ_[2]) = b := by rw [map_natCast,ZMod.natCast_zmod_val]
  have hu := unit_norm (red_odd (by rw [ht]; exact hb : (red (b.val : ℤ_[2])).val%2 = 1))
  rw [PadicInt.coe_natCast] at hu
  have he : ‖angular x - (b.val : ℤ_[2])‖ ≤ (2:ℝ)^(-3:ℤ) := by
    rw [small_iff,map_sub,ht,sub_self]
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at he
  refine ⟨b,(by decide +kernel : ∀ u : ZMod 8, u.val % 2 = 1 → u ∈ units) _ hb,?_,hu⟩
  rw [digit,show x - 2 ^ x.valuation * (b.val : ℚ_[2]) =
      2 ^ x.valuation * ((angular x : ℚ_[2]) - b.val) by rw [mul_sub,factor],
    norm_mul,show ‖(2:ℚ_[2]) ^ x.valuation‖ = ‖x‖ by
      rw [Padic.norm_eq_zpow_neg_valuation hx]; exact Padic.norm_p_zpow _]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem digit_match (hx : x ≠ 0) (m : ℤ) (h : 2 ∣ x.valuation - m) :
    ∃ b ∈ units, digit m b ≠ 0 ∧ (digit m b).valuation = m ∧ cl2 (digit m b) = cl2 x := by
  obtain ⟨b,hb,he,hu⟩ := representative hx
  have ha : digit m b ≠ 0 := mul_ne_zero (zpow_ne_zero m two_ne) (nonzero_norm hu)
  have hv : ‖digit m b‖ = (2:ℝ)^(-m) := by
    rw [digit,norm_mul,hu,mul_one]
    exact Padic.norm_p_zpow _
  rw [Padic.norm_eq_zpow_neg_valuation ha,Nat.cast_ofNat] at hv
  refine ⟨b,hb,ha,neg_injective ((zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective hv),?_⟩
  have hc := perturb hx he
  rw [sub_sub_cancel] at hc
  obtain ⟨k,hk⟩ := h
  have hp : cl2 ((2:ℚ_[2])^x.valuation) = cl2 ((2:ℚ_[2])^m) := by
    rw [show x.valuation = m + (k+k) by omega,zpow_add₀ two_ne,zpow_add₀ two_ne,← sq]
    have hn := zpow_ne_zero k two_ne
    rw [cl_mul (zpow_ne_zero _ two_ne) (pow_ne_zero _ hn),
      cl_square (pow_ne_zero _ hn) (IsSquare.sq _),add_zero]
  rw [← hc,digit,digit,cl_mul (zpow_ne_zero _ two_ne) (nonzero_norm hu),
    cl_mul (zpow_ne_zero _ two_ne) (nonzero_norm hu),hp]

end TwistCompatibility.Genus2.DyadicH.Sampling
