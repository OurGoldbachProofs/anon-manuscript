import Poisson.Quartic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Poisson.Analytic

def partialSum (x : ℚ) (n : ℕ) :=
  ((List.range n).map fun i => 2*x^(2*i+1)/(2*i+1:ℕ)).sum

def upper (x : ℚ) := Quartic.low x + 2*x^61/(61*(1-x^2))

theorem castSum (x : ℚ) (n : ℕ) :
    (partialSum x n : ℝ) =
      2*∑ i ∈ Finset.range n, (x:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    unfold partialSum at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
    simp only [List.map_singleton, List.sum_singleton, Rat.cast_add, ih]
    push_cast
    ring

theorem enclosure (x : ℚ) (hn : 0 ≤ (x:ℝ)) (hl : (x:ℝ) < 1)
    (tail : partialSum x 40 + 2*x^81/(1-x^2) ≤ upper x) :
    Real.log ((1+(x:ℝ))/(1-x)) ∈ Set.Icc (Quartic.low x : ℝ) (upper x : ℝ) := by
  have a := Real.sum_range_le_log_div hn hl 30
  have b := Real.log_div_le_sum_range_add hn hl 40
  have d : ((partialSum x 40 + 2*x^81/(1-x^2) : ℚ) : ℝ) ≤ (upper x : ℝ) := by
    exact_mod_cast tail
  push_cast at d
  rw [castSum] at d
  constructor
  · change (partialSum x 30 : ℝ) ≤ _
    rw [castSum]
    linarith only [a]
  · change _ ≤ _ + (x:ℝ)^81/(1-(x:ℝ)^2) at b
    rw [mul_div_assoc] at d
    linarith only [b,d]

theorem logTwo :
    Real.log 2 ∈ Set.Icc (Quartic.low (1/3) : ℝ) (upper (1/3) : ℝ) := by
  have h := enclosure (1/3) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show (1+((1/3:ℚ):ℝ))/(1-((1/3:ℚ):ℝ)) = 2 by norm_num] at h
  exact h

theorem logThree :
    Real.log 3 ∈ Set.Icc (Quartic.low (1/2) : ℝ) (upper (1/2) : ℝ) := by
  have h := enclosure (1/2) (by norm_num) (by norm_num) (by decide +kernel)
  rw [show (1+((1/2:ℚ):ℝ))/(1-((1/2:ℚ):ℝ)) = 3 by norm_num] at h
  exact h

#print axioms castSum
#print axioms enclosure
#print axioms logTwo
#print axioms logThree
end Poisson.Analytic

namespace Poisson.Analytic

def mono (n : ℕ) (lo hi : ℚ) : ℚ :=
  (hi^(n+1)-lo^(n+1))/(n+1:ℕ)
def first (i : ℕ) := mono (i+1) 0 (1/4)
def second (n : ℕ) : ℚ :=
  ((List.range (n+1)).map fun i =>
    ((List.range (n+1-i)).map fun j =>
      (Nat.choose n i : ℚ)*Nat.choose (n-i) j*(-1)^(i+j)*first i*first j).sum).sum

def slope (lo hi : ℚ) :=
  (4*second 0*mono 3 lo hi-2*second 1*mono 2 lo hi)/3

theorem integrals : 2/45*second 5 = 551/82575360 ∧
    192*slope 0 (1/4) = -7/36864 ∧ 64*slope (1/4) (1/2) = 23/110592 := by
  decide +kernel

theorem translation (r t z : ℝ) :
    (((t+z)^2-r^2/3)+((t-z)^2-r^2/3))/2 =
    (t^2-(r-z)^2/3)+(4*z^2-2*r*z)/3 := by ring

theorem optimize (A b D : ℝ) (h : 0 < A) :
    2*b*D*(b*D/A)-A*(b*D/A)^2 = (b*D)^2/A := by field_simp; ring

def increase (b : ℚ) (u v : ℤ) : ℚ :=
  (b*((23*v-21*u:ℤ):ℚ)/(110592*10^11))^2/(551/82575360)

theorem allSix :
    14/10^10 < increase (3/5) (327904341) (201123647) ∧
    14/10^10 < increase (4/7) (623036622) (371744868) ∧
    14/10^10 < increase (1/2) (-462234790) (-569996990) ∧
    14/10^10 < increase (6/13) (322629589) (191758310) ∧
    14/10^10 < increase (4/9) (641451454) (360557334) ∧
    14/10^10 < increase (2/5) (-660792424) (-365736140) := by decide +kernel

theorem length (r t : ℝ) (hr : r ≤ 1) (ht : |t| ≤ r) :
    (max 0 ((r+t)/2-1/5) + max 0 ((r-t)/2-1/5))/2 ≤ 2*r/5 := by
  rw [abs_le] at ht
  simp only [max_def]
  split_ifs <;> linarith

theorem noSmallJumps (x l : ℝ) (hx : 0 ≤ x)
    (he : l^2 = 2*l+2/5) (win : 1 < 2*x/(1+2*x)*l) :
    5/28 < x^2 := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at win
  have d : 1 < 2*x*(l-1) := by linarith
  have h' := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) d
  nlinarith only [h',congrArg (fun y : ℝ => 4*x^2*y) he]

#print axioms integrals
#print axioms translation
#print axioms optimize
#print axioms allSix
#print axioms length
#print axioms noSmallJumps
end Poisson.Analytic

namespace Poisson.Analytic
/-- Reserve one eighth of the orthogonal budget for the narrower support. -/
theorem remainder (x y : ℝ) :
    117/1000*x*y + 307/1000*y^2 + y^2/8 ≤ x^2/500+221/100*y^2 := by
  nlinarith only [sq_nonneg (4*x-117*y),sq_nonneg y]

theorem largeSide (s d G V : ℝ) (hs : 0 ≤ s) (hd : 0 < d)
    (hu : d ≤ 1/2) (hg : 0 ≤ G) (hv : V ≤ (1-d-s)*G) :
    d/(1-d)*V ≤ (1-s)*G-V := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  nlinarith only [hv,mul_nonneg (mul_nonneg hs hd.le) hg]

theorem smallSide (d G V : ℝ) (hd : 0 < d)
    (hu : d ≤ 1/2) (hg : 0 ≤ G) (hv : V ≤ d*G) :
    2*(1-d)/d*V ≤ (221/100-9/4*d)*G := by
  calc
    _ ≤ 2*(1-d)/d*(d*G) := mul_le_mul_of_nonneg_left hv
      (div_nonneg (by linarith) hd.le)
    _ = 2*(1-d)*G := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hg

theorem cross (d x y : ℝ) (hd : 0 < d) (hu : d ≤ 1/2) :
    x*y ≤ d/(1-d)*x^2/8+2*(1-d)/d*y^2 := by
  have h : 0 < 1-d := by linarith
  field_simp
  nlinarith only [sq_nonneg (d*x-4*(1-d)*y)]

#print axioms remainder
#print axioms largeSide
#print axioms smallSide
#print axioms cross
end Poisson.Analytic
