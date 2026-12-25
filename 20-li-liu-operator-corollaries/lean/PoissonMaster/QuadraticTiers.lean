import PoissonMaster.Proportions
open Finset
namespace PoissonMaster.Proportions
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem logInterval : (low : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (high : ℝ) := by
  have hl := Real.sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 12
  have hu := Real.log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 17
  have e : (1+(1:ℝ)/3)/(1-1/3) = 2 := by norm_num
  rw [e] at hl hu
  norm_num [high, low, List.range_succ, sum_range_succ] at hl hu ⊢
  constructor <;> linarith

def mix : ℝ := (Real.log 2 - low) / ((high:ℝ) - low)
theorem mixBounds : 0 ≤ mix ∧ mix ≤ 1 := by
  have h : (low:ℝ) < high := by exact_mod_cast (show low < high by decide +kernel)
  exact ⟨div_nonneg (sub_nonneg.mpr logInterval.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right logInterval.2 _)⟩

theorem mixLog : (1-mix)*(low:ℝ)+mix*(high:ℝ) = Real.log 2 := by
  have h : (low:ℝ) < high := by exact_mod_cast (show low < high by decide +kernel)
  unfold mix
  field_simp
  ring

def qpoly (f : List ℚ) : List ℚ := prod [1/4,-1/4] (prod (changeVar f) (changeVar f))
def mu (f : List ℚ) : ℚ := integral (prod [1/4,-1/4] (changeVar f))
def variance (f : List ℚ) : ℚ := integral (qpoly f)
def varianceZ (f : List ℚ) (l : ℚ) : ℚ := variance f + 2*l^2*(variance f)^2
def ceilingZ (f : List ℚ) (l : ℚ) : ℚ := l*variance f + 1/(4*l)
def cost (f : List ℚ) (b k loss l t : ℚ) : ℚ :=
  let q := qpoly f
  let a := 2*(q.zipIdx.map fun (x,i) => x*J t i).sum
  let d := 4*(q.zipIdx.map fun (x,i) => (q.zipIdx.map fun (y,j) =>
    x*y*(J t i+J t j)/(i+j+1:ℕ)).sum).sum
  a + l^2*d + 4*b*l*mu f*a + b*(loss+2-k)*varianceZ f l

def numerator (f : List ℚ) (b k loss u l t : ℚ) : ℚ :=
  b*k-1+2*b*u*mu f-u^2*cost f b k loss l t
def denominator (f : List ℚ) (b u l : ℚ) : ℚ := 2*b*(1+2*u*ceilingZ f l)

theorem cutQuadratic (v l y : ℝ) (hl : 0 < l) : y-l*(y^2-v) ≤ l*v+1/(4*l) := by
  field_simp
  nlinarith only [sq_nonneg (2*l*y-1)]

theorem quadraticPoint (v l y u : ℝ) (hl : 0 < l) (hu : 0 ≤ u) :
    (1+u*(y-l*(y^2-v)))^2 ≤ 1+2*u*(l*v+1/(4*l))+u^2*(y-l*(y^2-v))^2 := by
  linarith only [mul_le_mul_of_nonneg_left (cutQuadratic v l y hl) hu]

/-- The limiting Wick score (scaled by b) and the two event-side
first and second moments, before eliminating the good-set weight. -/
structure QuadraticData (f : List ℚ) (b k loss u l : ℚ) (p score linear second : ℝ) : Prop where
  wick : (1-mix)*(numerator f b k loss u l low : ℝ) +
    mix*(numerator f b k loss u l high : ℝ) +
    2*(b:ℝ)*(u:ℝ)^2*varianceZ f l ≤ score
  gap : score ≤ 2*(b:ℝ)*(p+2*(u:ℝ)*linear+(u:ℝ)^2*second)
  first : linear ≤ (ceilingZ f l : ℝ)*p
  second_le : second ≤ (varianceZ f l : ℝ)

theorem quadraticBridge {f : List ℚ} {b k loss u l w : ℚ} {p score linear second : ℝ}
    (params : 0 < b ∧ 0 < u ∧ 0 < denominator f b u l)
    (data : QuadraticData f b k loss u l p score linear second)
    (cert : test f b k loss u l w = true) : (w:ℝ) < p := by
  have hb : (0:ℝ) < b := by exact_mod_cast params.1
  have hu : (0:ℝ) < u := by exact_mod_cast params.2.1
  have hd : (0:ℝ) < denominator f b u l := by exact_mod_cast params.2.2
  have endpoint (t : ℚ) (ht : t ∈ [low,high]) :
      (w:ℝ)*denominator f b u l < numerator f b k loss u l t := by
    have hw : w < numerator f b k loss u l t / denominator f b u l :=
      of_decide_eq_true (List.all_eq_true.mp cert t ht)
    exact_mod_cast (lt_div_iff₀ params.2.2).mp hw
  have h0 := endpoint low (by simp)
  have h1 := endpoint high (by simp)
  obtain ⟨hl,hr⟩ := mixBounds
  have h : (w:ℝ)*denominator f b u l < (1-mix)*(numerator f b k loss u l low : ℝ) +
      mix*(numerator f b k loss u l high : ℝ) := by
    rcases hl.eq_or_lt with hh|hh
    · simpa [← hh] using h0
    linarith only [mul_lt_mul_of_pos_left h1 hh, mul_le_mul_of_nonneg_left h0.le (sub_nonneg.mpr hr)]
  apply (mul_lt_mul_iff_left₀ hd).mp
  refine h.trans_le ?_
  unfold denominator
  push_cast
  linarith only [data.wick, data.gap,
    mul_le_mul_of_nonneg_left data.first (show 0 ≤ 4*(b:ℝ)*u by positivity),
    mul_le_mul_of_nonneg_left data.second_le (show 0 ≤ 2*(b:ℝ)*(u:ℝ)^2 by positivity)]

theorem soFirst {p S z r : ℝ}
    (data : QuadraticData f₁ (3/5) 2 (1/2) (78/10000) (148/100) p S z r) :
    0.166692 < p := by
  convert quadraticBridge (by decide +kernel) data mixed.1 using 1
  norm_num

theorem soSecond {p S z r : ℝ}
    (data : QuadraticData f₂ (4/7) 2 (1/2) (547/10000) (154/100) p S z r) :
    0.125720 < p := by
  convert quadraticBridge (by decide +kernel) data mixed.2 using 1
  norm_num

theorem uspFirst {p S z r : ℝ}
    (data : QuadraticData f₁ (6/13) (5/2) 0 (755/100000) (147/100) p S z r) :
    0.166691 < p := by
  convert quadraticBridge (by decide +kernel) data symplectic.1 using 1
  norm_num

theorem uspSecond {p S z r : ℝ}
    (data : QuadraticData f₂ (4/9) (5/2) 0 (555/10000) (152/100) p S z r) :
    0.125710 < p := by
  convert quadraticBridge (by decide +kernel) data symplectic.2 using 1
  norm_num

end
end PoissonMaster.Proportions
