import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.EndomorphismRanks

/-- d is the rational dimension of the division algebra, m the size of
a matrix block over its residue field and h the multiplicity. -/
def bound (g d : ℚ) : ℚ := 8*g^3/d-2*g

theorem transfer {g d r : ℚ} (hg : 0 < g) (hd : 0 < d) (hr : 0 < r) :
    (g-d/(4*g))*(1/g+2/r) < 1 ↔ bound g d < r := by
  unfold bound
  field_simp
  constructor <;> intro t <;> linarith

theorem norm_rate {f m h : ℚ} (hf : 1 ≤ f) (hm : 0 < m) (hh : 1 ≤ h) :
    m/(2*h) ≤ f*m/(2*(1+f*(h-1))) := by
  have hf' : 0 < f := by linarith
  have hh' : 0 < h := by linarith
  have h1 : 0 < 1+f*(h-1) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hf) hm.le]

theorem block_ratio {g h d m : ℚ} (hg : 0 < g) (hh : 0 < h) (e : 2*g*m=h*d) :
    m/(2*h) = d/(4*g) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

theorem norm_error (f m h : ℚ) :
    (1+f*(h-1))*m + (f-1)*m = f*m*h := by ring

theorem rm {g : ℚ} (hg : 0 < g) : bound g g = 8*g^2-2*g := by
  unfold bound
  field_simp

theorem qm (g e : ℚ) : bound g (4*e) = 2*g^3/e-2*g := by
  unfold bound
  rw [div_mul_eq_div_div]
  ring

theorem samples :
    bound 2 2 = 28 ∧ bound 3 3 = 66 ∧ bound 4 4 = 120 ∧ bound 2 1 = 60 := by
  norm_num [bound]

theorem lie_obstruction (d m : ℕ) (hd : 4 ≤ d) (hm : 0 < m) : d*m ≠ 2 := by
  have h := Nat.mul_le_mul hd hm
  omega

theorem rank_decay {g d r m : ℚ} (hg : 1 ≤ g) (hd : 0 < d) (hdg : d ≤ g)
    (hr : bound g d ≤ r) (hm : r ≤ m*d) :
    4*g ≤ m := by
  have gp : 0 < g := by linarith
  have big : 8*g^2-2*g ≤ bound g d := by
    rw [← rm gp]
    unfold bound
    gcongr
  by_contra! h
  have up := mul_lt_mul_of_pos_right h hd
  nlinarith [mul_le_mul_of_nonneg_left hdg gp.le]

theorem full_support (k : ℚ) :
    4*(k+1)*k^2 - 2*k = 2*k*(2*k^2+2*k-1) := by ring

theorem two_projections {k : ℚ} (hk : 2 < k) :
    12*k^2-2*k < 4*(k+1)*k^2-2*k := by
  have kp : 0 < k := by linarith
  nlinarith [mul_pos (sub_pos.mpr hk) (sq_pos_of_pos kp)]

theorem heterogeneous (a b g : ℚ) :
    4*(2*a+2*b-1)*g^2-2*g - (8*a*g^2-2*g) = 4*(2*b-1)*g^2 := by ring

theorem pure_columns (a b joint : ℕ) (h : a+7 ≤ b) (hb : b ≤ joint) :
    7 ≤ joint-a := by omega

end AbelianArtinAllG.EndomorphismRanks

#print axioms AbelianArtinAllG.EndomorphismRanks.transfer
#print axioms AbelianArtinAllG.EndomorphismRanks.norm_rate
#print axioms AbelianArtinAllG.EndomorphismRanks.block_ratio
#print axioms AbelianArtinAllG.EndomorphismRanks.norm_error
#print axioms AbelianArtinAllG.EndomorphismRanks.rm
#print axioms AbelianArtinAllG.EndomorphismRanks.qm
#print axioms AbelianArtinAllG.EndomorphismRanks.samples
#print axioms AbelianArtinAllG.EndomorphismRanks.lie_obstruction
#print axioms AbelianArtinAllG.EndomorphismRanks.rank_decay
#print axioms AbelianArtinAllG.EndomorphismRanks.full_support
#print axioms AbelianArtinAllG.EndomorphismRanks.two_projections
#print axioms AbelianArtinAllG.EndomorphismRanks.heterogeneous
#print axioms AbelianArtinAllG.EndomorphismRanks.pure_columns
