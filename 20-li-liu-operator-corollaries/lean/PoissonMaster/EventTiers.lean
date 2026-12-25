import PoissonMaster.QuadraticTiers
import PoissonMaster.ProportionBridge

namespace PoissonMaster.Proportions
open Finset
noncomputable section
set_option maxHeartbeats 1400000

def firstCost (f : List ℚ) (t : ℚ) :=
  2*(((qpoly f).zipIdx.map fun (x,i) => x*J t i).sum)
def pairCost (f : List ℚ) (t : ℚ) :=
  4*((qpoly f).zipIdx.map fun (x,i) => ((qpoly f).zipIdx.map fun (y,j) =>
    x*y*(J t i+J t j)/(i+j+1:ℕ)).sum).sum
def interpolate (g : ℚ → ℚ) : ℝ := (1-mix)*(g low:ℝ)+mix*(g high:ℝ)

def wickScore (f : List ℚ) (b k loss u l : ℚ) (A B : ℝ) :=
  let V := (varianceZ f l : ℝ)
  let mass := 1+(u:ℝ)^2*(A+(l:ℝ)^2*B)
  let edge := (u:ℝ)*mu f-2*(u:ℝ)^2*l*mu f*A
  (b:ℝ)*((k:ℝ)*(1+(u:ℝ)^2*V)-(loss:ℝ)*(u:ℝ)^2*V+2*edge)-mass

theorem scoreEndpoint (f : List ℚ) (b k loss u l t : ℚ) :
    (numerator f b k loss u l t:ℝ)+2*(b:ℝ)*(u:ℝ)^2*varianceZ f l =
      wickScore f b k loss u l (firstCost f t) (pairCost f t) := by
  have h : cost f b k loss l t = firstCost f t + l^2 * pairCost f t +
      4*b*l*mu f*firstCost f t + b*(loss+2-k)*varianceZ f l := rfl
  unfold numerator wickScore
  rw [h]
  dsimp only
  push_cast
  ring

theorem scoreIdentity (f : List ℚ) (b k loss u l : ℚ) :
    interpolate (numerator f b k loss u l)+2*(b:ℝ)*(u:ℝ)^2*varianceZ f l =
      wickScore f b k loss u l (interpolate (firstCost f)) (interpolate (pairCost f)) := by
  have h (t : ℚ) := eq_sub_of_add_eq (scoreEndpoint f b k loss u l t)
  unfold interpolate
  rw [h low,h high]
  unfold wickScore
  dsimp only
  ring

variable {ι : Type*} [Fintype ι]

def prob (w : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, w i
def first (w Y : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, w i * Y i
def second (w Y : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, w i * Y i ^ 2
def center (w Y : ι → ℝ) (S : Finset ι) (u : ℝ) :=
  ∑ i ∈ S, w i * (1+u*Y i)^2

omit [Fintype ι] in
theorem centerExpand (w Y : ι → ℝ) (S : Finset ι) (u : ℝ) :
    center w Y S u = prob w S + 2*u*first w Y S + u^2*second w Y S := by
  unfold center prob first second
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def cut (f : List ℚ) (l : ℚ) (Y : ι → ℝ) (i : ι) :=
  Y i-(l:ℝ)*(Y i^2-(variance f:ℝ))

theorem quadraticEvents (f : List ℚ) (b k loss u l : ℚ) (hl : 0 < l)
    (w Y : ι → ℝ) (S : Finset ι) (hw : ∀ i, 0 ≤ w i)
    (moment : second w (cut f l Y) univ = (varianceZ f l:ℝ))
    (score : ℝ) (formula : wickScore f b k loss u l
      (interpolate (firstCost f)) (interpolate (pairCost f)) ≤ score)
    (event : score ≤ 2*(b:ℝ)*center w (cut f l Y) S u) :
    QuadraticData f b k loss u l (prob w S) score (first w (cut f l Y) S)
      (second w (cut f l Y) S) := by
  refine ⟨(scoreIdentity _ _ _ _ _ _).le.trans formula,by rwa [centerExpand] at event,?_,?_⟩
  · unfold first prob
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm (ceilingZ f l:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    unfold ceilingZ
    push_cast
    exact cutQuadratic _ _ _ (by exact_mod_cast hl)
  · rw [← moment]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))

theorem linearEvents (f : List ℚ) (b k loss : ℚ) (w Y : ι → ℝ) (S : Finset ι)
    (hw : ∀ i, 0 ≤ w i) (hn : prob w univ = 1) (hzero : first w Y univ = 0)
    (moment : second w Y univ = (variance3 f : ℝ))
    (event : (target3 f b k loss:ℝ)+2*(b:ℝ)*variance3 f ≤ 2*(b:ℝ)*center w Y S 1) :
    LinearData f b k loss (prob w S) (first w Y S) (second w Y S) := by
  classical
  refine ⟨sum_nonneg fun i _ => hw i, centeredCauchy _ _ _ hw,?_,?_⟩
  · have h₁ : prob w Sᶜ = 1-prob w S := by
      rw [← hn,eq_sub_iff_add_eq,add_comm]
      exact sum_add_sum_compl _ _
    have h₂ : first w Y Sᶜ = - first w Y S := by
      apply eq_neg_of_add_eq_zero_left
      rw [add_comm,← hzero]
      exact sum_add_sum_compl _ _
    have h₃ : second w Y Sᶜ = (variance3 f:ℝ)-second w Y S := by
      rw [← moment,eq_sub_iff_add_eq,add_comm]
      exact sum_add_sum_compl _ _
    rw [← h₁,← h₃,← neg_sq (first w Y S),← h₂]
    exact centeredCauchy _ _ _ hw
  simpa only [centerExpand,mul_one,one_pow,one_mul] using event

end
end PoissonMaster.Proportions
