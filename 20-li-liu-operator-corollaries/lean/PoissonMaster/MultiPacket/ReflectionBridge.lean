import PoissonMaster.MultiPacket.TransferBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace PoissonMaster.MultiPacket
open Finset
noncomputable section
variable {ι κ π : Type*} [Fintype ι] [Fintype κ] [Fintype π]
open PoissonMaster.Reflection

/-- x and y are norms of the constant and the mean-zero components.
The parent inequality is the integrated bound for the constant component. -/
structure Priced (T : Test ι) (B : Bins ι κ) (π : Type*) [Fintype π]
    (L k δ τ a c : ℝ) where
  slope : T.slope = -(1/2)
  branch : T.k = k
  prices : ∀ i j, 1 < B.cost i + B.cost j → 1 ≤ T.cost i * T.cost j
  s : π → ℝ
  range : ∀ i, s i ≤ 1
  x : π → ℝ
  y : π → ℝ
  m : π → ℝ
  child : π → ℝ
  shares : π → ℝ
  flat : π → ℝ
  norm : T.G = ∑ i, (x i ^ 2 + y i ^ 2)
  center : (∑ i, T.v i ^ 2) = ∑ i, (1-s i)*x i^2
  account : 2*T.E - B.correction T.v = ∑ i, shares i
  parent : ∀ i, flat i ≤ (L-k-δ)*(1-s i) + (L-m i)*s i
  inverse : ∀ i, shares i - child i ≤ flat i*x i^2 +
      (1-s i)*(a*y i^2 + c*x i*y i)
  deletion : ∑ i, child i ≤ ∑ i, s i * (m i*x i^2+L*y i^2)

variable {T : Test ι} {B : Bins ι κ}

theorem priced_bound {L k δ τ a c : ℝ} (A : Priced T B π L k δ τ a c)
    (hd : 0 < δ) (hc : c^2 ≤ 4*δ*(L-τ-a)) :
    T.benefit ≤ L*T.G - τ * ∑ i, (1-A.s i)*A.y i^2 := by
  have row (i : π) :
      k*((1-A.s i)*A.x i^2) + (A.shares i-A.child i) +
        A.s i*(A.m i*A.x i^2+L*A.y i^2) ≤
      L*(A.x i^2 + A.y i^2) - τ*((1-A.s i)*A.y i^2) := by
    have q := Reflection.payCross δ (L-τ-a) c (A.x i) (A.y i) hd hc
    linarith only [A.inverse i,mul_le_mul_of_nonneg_right (A.parent i) (sq_nonneg (A.x i)),
      mul_le_mul_of_nonneg_left q (sub_nonneg.mpr (A.range i))]
  have h := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,
    ← mul_sum,← mul_sum,← A.norm,← A.center,← A.account] at h
  rw [Test.benefit,A.branch,A.slope,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [h,A.deletion,reflected_charge T B A.prices]

theorem mixed_wall (A : Priced T B π (4409/2000) 2 (65/100000) (1/8)
    (1/(4*(211/100-1/2))) (2*(474/1000)/Real.sqrt 192))
    (x : ℝ) (hx : 0 ≤ x) (hg : 0 < T.G)
    (win : T.G < 2*x/(1+2*x)*T.benefit) : 1000/2409 < x := by
  apply Limits.mixed _ _ _ hx hg _ win
  apply (priced_bound A (by norm_num) (by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num)).trans
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (A.range i)) (sq_nonneg _)))

theorem single_wall (A : Priced T B π (34/25) 1 (16/10000) (28/100)
    (1/(4*(127/100-1/2))) (2*(48/100)/Real.sqrt 192))
    (x : ℝ) (hx : 0 ≤ x) (hg : 0 < T.G)
    (win : T.G < 2*x/(1+2*x)*T.benefit) : 25/18 < x := by
  apply Limits.oneSide _ _ _ hx hg _ win
  apply (priced_bound A (by norm_num) (by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num)).trans
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (A.range i)) (sq_nonneg _)))

theorem two_determinant (u d : ℝ) (hu : u ≤ 1) (h : u+d ≤ 1194/1000)
    (hd : d ≤ 597/1000) :
    u*d ≤ 4*(1403/1000-34/25+28/100*(1-u))*(1403/1000-1367/1000*d) := by
  by_cases hl : d ≤ 194/1000
  · nlinarith only [hl,hu,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  · nlinarith only [h,hd,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (le_of_not_ge hl)),
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h)]

theorem coupled_wall (u d x G J F R X Y cross : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hd' : d ≤ 597/1000)
    (hs : u+d ≤ 1194/1000) (hx : 0 ≤ x) (hg : 0 < G+J)
    (wide : F + ((1403/1000-34/25+28/100*(1-u))/u)*X^2 ≤ 1403/1000*G)
    (narrow : R + ((1403/1000-1367/1000*d)/d)*Y^2 ≤ 1403/1000*J)
    (hc : cross ≤ X*Y) (win : G+J < 2*x/(1+2*x)*(F+R+cross)) : 500/403 < x := by
  have det := two_determinant u d hu' hs hd'
  have a := Reflection.payCross ((1403/1000-34/25+28/100*(1-u))/u)
    ((1403/1000-1367/1000*d)/d) 1 X Y
    (div_pos (by linarith only [hu']) hu) (by
      field_simp
      linarith only [det])
  exact Limits.bothSides _ _ _ hx hg (by linarith only [a,wide,narrow,hc]) win

end
end PoissonMaster.MultiPacket
