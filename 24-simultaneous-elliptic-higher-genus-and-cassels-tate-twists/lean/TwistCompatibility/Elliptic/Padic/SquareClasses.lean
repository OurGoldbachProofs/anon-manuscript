import TwistCompatibility.Elliptic.Mixed.OddImage
import Mathlib.NumberTheory.LegendreSymbol.Basic

noncomputable section
namespace TwistCompatibility.Elliptic.Odd

open Mixed.Isogeny
open scoped Classical

local notation "𝔽" => ZMod 2
variable {p : ℕ} [Fact p.Prime]

/-- The valuation bit is first. Zero is never a representative. -/
abbrev Class := 𝔽 × 𝔽

def bit (x : ZMod p) : 𝔽 := if IsSquare x then 0 else 1

theorem bit_mul {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    bit (a*b) = bit a + bit b := by
  simp only [bit, ← quadraticChar_one_iff_isSquare (mul_ne_zero ha hb),
    ← quadraticChar_one_iff_isSquare ha, ← quadraticChar_one_iff_isSquare hb, map_mul]
  rcases quadraticChar_dichotomy ha with h|h <;>
    rcases quadraticChar_dichotomy hb with k|k <;> rw [h,k] <;> decide +kernel

theorem prime_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

def angular (x : ℚ_[p]) : ℤ_[p] := ⟨x / (p : ℚ_[p]) ^ x.valuation, by
  change ‖x / (p : ℚ_[p]) ^ x.valuation‖ ≤ 1
  by_cases h : x = 0
  · simp [h]
  rw [norm_div,Padic.norm_p_zpow,Padic.norm_eq_zpow_neg_valuation h]
  exact div_self_le_one _⟩

theorem angular_nonzero {x : ℚ_[p]} (hx : x ≠ 0) : PadicInt.toZMod (angular x) ≠ 0 := by
  rw [Ne,Mixed.Isogeny.small_iff,PadicInt.norm_def]
  change ¬‖x / (p : ℚ_[p]) ^ x.valuation‖ < 1
  rw [norm_div,Padic.norm_p_zpow,← Padic.norm_eq_zpow_neg_valuation hx,div_self (norm_ne_zero_iff.mpr hx)]
  exact lt_irrefl _

theorem angular_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    angular (x*y) = angular x * angular y := by
  apply Subtype.ext
  change x*y/(p : ℚ_[p]) ^ (x*y).valuation =
    x/(p : ℚ_[p]) ^ x.valuation * (y/(p : ℚ_[p]) ^ y.valuation)
  rw [Padic.valuation_mul hx hy,zpow_add₀ prime_ne,mul_div_mul_comm]

def cl (x : ℚ_[p]) : Class := (x.valuation, bit (PadicInt.toZMod (angular x)))

theorem cl_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    cl (x*y) = cl x + cl y := by
  simp only [cl,Padic.valuation_mul hx hy,Int.cast_add,angular_mul hx hy,map_mul,
    bit_mul (angular_nonzero hx) (angular_nonzero hy),Prod.mk_add_mk]

theorem twice (u : Class) : u + u = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

theorem cl_square {x : ℚ_[p]} (hx : x ≠ 0) (hs : IsSquare x) : cl x = 0 := by
  obtain ⟨z,rfl⟩ := hs
  have hz := left_ne_zero_of_mul hx
  rw [cl_mul hz hz,twice]

theorem square_iff (hp : p ≠ 2) {x : ℚ_[p]} (hx : x ≠ 0) :
    IsSquare x ↔ cl x = 0 := by
  refine ⟨cl_square hx,fun hc => ?_⟩
  have hv : (x.valuation : 𝔽) = 0 := congrArg Prod.fst hc
  have hu : bit (PadicInt.toZMod (angular x)) = 0 := congrArg Prod.snd hc
  rw [bit] at hu
  split at hu
  · rename_i h
    obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.valuation 2).mp hv
    obtain ⟨a,ha⟩ := lift_unit hp (angular x) (angular_nonzero hx) h
    change x / (p : ℚ_[p]) ^ x.valuation = a * a at ha
    rw [div_eq_iff (zpow_ne_zero _ prime_ne)] at ha
    refine ⟨a * (p : ℚ_[p]) ^ m,?_⟩
    rw [ha,hm,show ((2:ℕ) : ℤ) * m = m+m by ring,zpow_add₀ prime_ne]
    ring
  · exact absurd hu one_ne_zero

theorem unit_norm {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) : ‖(x : ℚ_[p])‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x) (not_lt.mp (mt (Mixed.Isogeny.small_iff x).mpr hx))

theorem norm_one_val {x : ℚ_[p]} (hx : ‖x‖ = 1) : x.valuation = 0 := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have ht : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hn,← zpow_zero (p : ℝ),
    (zpow_right_strictMono₀ ht).injective.eq_iff,neg_eq_zero] at hx
  exact hx

theorem cl_unit {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) :
    cl (x : ℚ_[p]) = (0,bit (PadicInt.toZMod x)) := by
  have hv := norm_one_val (unit_norm hx)
  have h : angular (x : ℚ_[p]) = x := by
    apply Subtype.ext
    change (x : ℚ_[p]) / (p : ℚ_[p]) ^ (x : ℚ_[p]).valuation = x
    rw [hv,zpow_zero,div_one]
  rw [cl,hv,h,Int.cast_zero]

theorem cl_prime : cl (p : ℚ_[p]) = (1,0) := by
  have h : angular (p : ℚ_[p]) = 1 := by
    apply Subtype.ext
    change (p : ℚ_[p]) / (p : ℚ_[p]) ^ (p : ℚ_[p]).valuation = 1
    rw [Padic.valuation_p,zpow_one,div_self prime_ne]
  simp [cl,h,bit]

theorem cl_neg {x : ℚ_[p]} (hx : x ≠ 0) : cl (-x) = cl (-1 : ℚ_[p]) + cl x := by
  rw [← cl_mul (neg_ne_zero.mpr one_ne_zero) hx, neg_one_mul]

theorem nonsquare_unit (hp : p ≠ 2) :
    ∃ u : ℤ_[p], PadicInt.toZMod u ≠ 0 ∧ cl (u : ℚ_[p]) = (0,1) := by
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  have hn : PadicInt.toZMod (u.val : ℤ_[p]) ≠ 0 := by
    simp only [map_natCast,ZMod.natCast_zmod_val]
    rintro rfl
    exact hu IsSquare.zero
  exact ⟨_,hn,by rw [cl_unit hn,map_natCast,ZMod.natCast_zmod_val,bit,ite_eq_right hu]⟩

end TwistCompatibility.Elliptic.Odd
