import TwistCompatibility.Elliptic.Mixed.Dyadic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Gaussian
open TwistCompatibility.Elliptic.Mixed.Dyadic QuadraticAlgebra

abbrev K := QuadraticAlgebra ℚ_[2] (-1) 0

theorem no_root (a : ℚ_[2]) : a^2 ≠ -1 := by
  intro h
  have e := pair a 1 (by rw [h]; norm_num)
  rw [e.1,Padic.valuation_one] at e
  exact lt_irrefl _ e.2.1

local instance noSquare : Fact (∀ a : ℚ_[2], a^2 ≠ -1 + 0*a) :=
  ⟨fun a => by simpa using no_root a⟩

def i : K := ⟨0,1⟩
def κ (x : ℚ_[2]) : K := ⟨x,-2⟩

theorem i_squared : i^2 = -1 := by
  ext <;> simp [i,sq]

theorem point : (4:ℚ)^2 = 2^3 + 4*2 ∧
    (⟨2,-2⟩ : QuadraticAlgebra ℚ (-1) 0) =
      (⟨1,-1⟩ : QuadraticAlgebra ℚ (-1) 0)^2 * ⟨1,1⟩ := by
  constructor
  · norm_num
  · ext <;> norm_num [sq]

theorem point_local : κ 2 = (1-i)^2 * (1+i) := by
  ext <;> norm_num [κ,i,sq]

theorem i_impossible (x y : ℚ_[2]) (h : y^2 = x^3 + 4*x) (a : K) :
    κ x ≠ i * a^2 := by
  intro e
  have hr := congrArg re e
  have hi := congrArg im e
  simp only [κ,i,sq,re_mul,im_mul] at hr hi
  exact exclude_i x y a.re a.im h (by linear_combination -hi) (by linear_combination hr)

/-- Third intersection with the secant through the point (2,4). -/
theorem secant (x y : ℚ_[2]) (h : y^2 = x^3 + 4*x) (hx : x ≠ 2) :
    ∃ x' y' : ℚ_[2], y'^2 = x'^3 + 4*x' ∧ ∃ a : K, κ x * κ 2 * κ x' = a^2 := by
  let m := (y-4)/(x-2)
  have hl : y = m*(x-2)+4 := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]; ring
  rw [hl] at h
  have e : m^2*(x-2) + 8*m = x^2 + 2*x + 8 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination h
  let z := m^2-x-2
  have ez : m^2*(z-2) + 8*m = z^2 + 2*z + 8 := by
    unfold z
    linear_combination e
  refine ⟨z,m*(z-2)+4,?_,⟨4-2*m,2*m⟩,?_⟩
  · linear_combination (z-2) * ez
  ext <;> simp only [κ,sq,re_mul,im_mul,z]
  · linear_combination 2*e
  · linear_combination -2*e

/-- Exclude the fourth class directly, without assuming closure of the
local image under multiplication. -/
theorem product_impossible (x y : ℚ_[2]) (h : y^2 = x^3 + 4*x) (a : K) :
    κ x ≠ (i*(1+i)) * a^2 := by
  intro e
  have hx : x ≠ 2 := by
    intro he
    subst x
    have en : (1+i : K) ≠ 0 := by
      intro hn
      have t := congrArg im hn
      norm_num [i] at t
    rw [point_local] at e
    have eq : (1-i)^2 = i*a^2 := mul_right_cancel₀ en (by rw [e]; ring)
    have hi := congrArg im eq
    have hr := congrArg re eq
    simp only [i,sq,im_mul,re_mul,re_sub,im_sub,re_one,im_one] at hi hr
    have hp := pair a.re a.im (by linear_combination -hi)
    exact (mul_ne_zero hp.2.2.1 hp.2.2.2) (by linear_combination hr/2)
  obtain ⟨z,w,hz,b,hb⟩ := secant x y h hx
  let c := (1+i)*a*(1-i)
  have hp : κ x * κ 2 = i*c^2 := by rw [e,point_local]; unfold c; ring
  have ht (t : ℚ_[2]) : κ t ≠ 0 := by
    intro h0
    have q := congrArg im h0
    norm_num [κ] at q
  have hn : c ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero] at hp
    exact mul_ne_zero (ht x) (ht 2) hp
  rw [hp] at hb
  have hi : i ≠ 0 := by intro he; have t := i_squared; rw [he] at t; norm_num at t
  apply i_impossible z w hz (b/(i*c))
  rw [div_pow,← hb,mul_pow]
  field_simp
  unfold c
  ring

end TwistCompatibility.Elliptic.Mixed.Gaussian
