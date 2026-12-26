import CondensedApex.ProjectionDegree

/-! Number of restrictions times their exact prices. Only the source
contributes a Grassmannian factor. -/

noncomputable section
namespace CondensedZenith.Direct
open CondensedDeep CondensedApex.Projection
variable {r n b l : ℕ}

def sampling (b l : ℕ) := l*(b-l)/3

def allocation (r : ℕ) := 24*r^2/7+r+4

def power (n b l : ℕ) : ℝ :=
  ((l*(n-l):ℕ):ℝ) + ((l*b:ℕ):ℝ) - sampling b l + 1 + Degree.expon l 0 0

theorem quadratic (x y z : ℝ) :
    x*(y-x)+x*z-x*(z-x)/3-x^2/2 =
      (3*y+2*z)^2/42-(7*x-3*y-2*z)^2/42 := by ring

theorem optimize (y z : ℝ) :
    (3*y+2*z)^2/42 = 4*y*z/7+(3*y-2*z)^2/42 := by ring

theorem budget (hl : l ≤ 2*r) : power (2*r) (3*r) l ≤ allocation r := by
  have h : l*(3*r-l) ≤ 3*sampling (3*r) l + 2 := by unfold sampling; omega
  have h' : 24*r^2 ≤ 7*(24*r^2/7)+6 := by omega
  have ht : ((l*(3*r-l):ℕ):ℝ) ≤ 3*sampling (3*r) l + 2 := by exact_mod_cast h
  have ht' : 24*(r:ℝ)^2 ≤ 7*((24*r^2/7:ℕ):ℝ)+6 := by exact_mod_cast h'
  have hl' : (l:ℝ) ≤ 2*r := by exact_mod_cast hl
  unfold power allocation Degree.expon
  rw [Nat.cast_mul,Nat.cast_sub hl]
  rw [Nat.cast_mul,Nat.cast_sub (by omega : l ≤ 3*r)] at ht
  push_cast at ht ⊢
  linarith only [ht,ht',hl',sq_nonneg (7*(l:ℝ)-12*r)]

lemma sampling_bound (hl : l ≤ b) : 3 * sampling b l + l*l ≤ l*b := by
  have h := Nat.mul_sub_left_distrib l b l
  have := Nat.mul_le_mul_left l hl
  unfold sampling
  omega

lemma exact_rate {q : ℝ} (hq : 1 ≤ q) (hl : l ≤ b) {m : ℝ} (hm : 0 ≤ m) :
    rate (q^sampling b l) (q^(l*b)) (q^(l*l)) m ((l:ℝ)*b*q+2) ≤
      4*(q^(l*b)/q^sampling b l*m*((b:ℝ)^2+3)*q) := by
  have hp := zero_lt_one.trans_le hq
  have h : (q^sampling b l)^2*q^(l*l) ≤ q^(l*b)/q^sampling b l := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ hq (by have hh := sampling_bound hl; omega)
  have hq' : (l:ℝ) ≤ b := by exact_mod_cast hl
  have he := mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) b)
  unfold rate
  refine mul_le_mul_of_nonneg_left
    ((add_le_add_left (mul_le_mul_of_nonneg_right h hm) _).trans ?_) (by norm_num)
  calc
    _ = (q^(l*b)/q^sampling b l*m) * ((l:ℝ)*b*q+3) := by ring
    _ ≤ _ := by
      rw [mul_assoc _ ((b:ℝ)^2+3)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hq,mul_le_mul_of_nonneg_right he hp.le]

def cost (q m : ℝ) (b l : ℕ) := Layers.size q l 0 0 *
  rate (q^sampling b l) (q^(l*b)) (q^(l*l)) m ((l:ℝ)*b*q+2)

theorem estimate {q : ℝ} (hq : 1 ≤ q) (hl : l ≤ b)
    {m h : ℝ} (hm : 0 ≤ m) (hh : h ≤ 2*q^(l*(n-l))) :
    h * cost q m b l ≤ leadingFactor b * m * q^power n b l := by
  have hp := zero_lt_one.trans_le hq
  unfold cost
  rw [Degree.size_exact hp (Nat.zero_le l)]
  apply le_trans (mul_le_mul_of_nonneg_right hh (by unfold rate; positivity))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exact_rate hq hl hm) (by positivity)) (by positivity))
  unfold power leadingFactor
  rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_sub hp,Real.rpow_add hp,
    Real.rpow_one,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast]
  exact le_of_eq (by ring)

end CondensedZenith.Direct
