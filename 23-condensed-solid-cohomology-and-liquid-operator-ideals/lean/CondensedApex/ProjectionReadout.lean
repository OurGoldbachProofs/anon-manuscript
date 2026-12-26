import CondensedApex.ProjectionDegree

/-! Quantitative checks for testing paired directions on all dimensions.
All sizes are logged relative to the top flag count. -/

noncomputable section
namespace CondensedApex.Projection

def power : ℝ := 44909/50000

def c : ℝ := 2 - 1 / power

def alpha : ℝ := 1 / (2*c-1)

def alphaUsed : ℝ := alpha - 1/1000000

def volume (x : ℝ) := x * (2-x)

def allowance (x : ℝ) := 2*c*volume x - alphaUsed

def scale (x : ℝ) := volume x + 2*allowance x

def slack : ℝ := 1/20000

theorem parameters : 0 < c ∧ c < 1 ∧ 1 < alpha ∧ 2*c*alpha = alpha+1 ∧
    2 / (4-Real.sqrt 3) < power ∧ power < 1 ∧
    0 < slack ∧ c*(2*alpha) - alpha = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ht : Real.sqrt 3 ≤ 7/4 := by nlinarith only [h]
  have hp : 2 / (4-Real.sqrt 3) < power := by
    rw [div_lt_iff₀ (by linarith : 0 < 4-Real.sqrt 3)]
    unfold power
    linarith
  refine ⟨?_,?_,?_,?_,hp,?_,?_,?_⟩ <;> norm_num [slack,alpha,c,power]

theorem price_curve (x : ℝ) :
    c * scale x + slack ≤ alphaUsed + x^2/2 := by
  unfold scale allowance volume slack alphaUsed alpha c power
  norm_num
  linarith only [sq_nonneg (2*((39818:ℝ)/44909)*(1+4*(39818/44909))*(x-1)+x)]

theorem both_readers {x e : ℝ} (he : 0 ≤ e) (hs : 3*e ≤ slack)
    (hm : x^2/2-e ≤ allowance x) :
    let signal := x^2/2-e
    let queries := 2*(allowance x-signal)
    let rank := volume x + x^2 + queries
    0 ≤ queries ∧ allowance x - queries/2 = signal ∧
      scale x ≤ rank ∧ c*rank ≤ alphaUsed + signal := by
  dsimp
  obtain ⟨_,hc,_⟩ := parameters
  refine ⟨by linarith,by ring,by unfold scale; linarith,?_⟩
  have h := price_curve x
  unfold scale at h
  linarith only [h,hs,mul_le_mul_of_nonneg_right hc.le he]

theorem large_exception {u e : ℝ} (hu : 0 ≤ u)
    (he : e ≤ 1/10000000) (hj : u ≤ alphaUsed - 1 + e) :
    c*2 ≤ alphaUsed + 1-u ∧
      c*(2*alphaUsed - 2*u + e) ≤ alphaUsed + 1-u := by
  have hc : c = 39818/44909 := by norm_num [c,power]
  have ha : alpha = 44909/34727 := by norm_num [alpha,c,power]
  unfold alphaUsed at hj ⊢
  rw [ha] at hj ⊢
  rw [hc]
  constructor <;> linarith

theorem collision_slack : c*(2*alphaUsed) ≤ alphaUsed + 1 - 1/10000000 := by
  norm_num [alphaUsed,alpha,c,power]

end CondensedApex.Projection
