import CondensedApex.HalfTables
import CondensedApex.LowerLocal

/-! Local rigidity as an operator inequality with optimized input prices. -/

noncomputable section
namespace CondensedApex.Half
open CondensedApex.Rigidity
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price
open CondensedAnalytic.OperatorIdeals.Lower (basis)

lemma four_signs : Signs (n := 4) H := by
  refine ⟨by decide,fun i j => (absH i j).le,?_,?_⟩ <;>
    intro i j <;> fin_cases i <;> fin_cases j <;> norm_num [H,Fin.sum_univ_four,basis]

def perturb (a : ℝ) (u : Vec) : Vec := fun i => (if i = 0 then a else 1) + u i

lemma perturb_sq (a : ℝ) (u : Vec) (i : I) : perturb a u i ^ 2 = wt a u i := by
  by_cases h : i = 0 <;> simp [perturb,wt,high,solo,h]

variable {a t : ℝ} {u v : Vec}

lemma perturb_sum (a : ℝ) (hu : Motion t u) : ∑ i, perturb a u i = a+3 := by
  norm_num [perturb,Fin.sum_univ_four]
  linarith only [hu.cent]

lemma perturb_pos (ha : window a) (hu : Motion t u) (i : I) : 0 ≤ perturb a u i := by
  have hl := ha.1
  unfold leftEnd at hl
  have hi := (abs_le.mp (hu.small i)).1
  unfold perturb
  split <;> linarith only [hl,hi,hu.tiny]

theorem local_ratio (e : Fin 4 ↪ ℕ) (ha : window a) (meet : splitCost a = pivotCost a)
    (hu : Motion t u) (hv : Motion t v)
    (hit : ∃ i, t ≤ |u i| ∨ t ≤ |v i|) :
    quotient e H (perturb a u) (perturb a v) < (splitCost a)^3 / (a+3)^4 := by
  obtain ⟨z,hz,X,Y,he,hc⟩ := local_maximum ha meet hu hv hit
  refine ratio e four_signs (perturb_pos ha hu) (perturb_pos ha hv) X Y ?_ ?_
  · intro i j
    have h := congrArg (fun M : Mat => M i j) he
    simp only [Matrix.sum_apply,Matrix.vecMulVec_apply,weightedMatrix,Matrix.of_apply] at h
    rw [perturb_sq,perturb_sq,h]
    ring
  have ha' : 0 < a+3 := by
    have h := ha.1
    unfold leftEnd at h
    linarith
  simp only [mass_rank,lengthV] at hc
  rw [perturb_sum a hu,perturb_sum a hv,hc,
    show ((a+3)*(a+3))^2 = (a+3)^4 by ring,div_mul_cancel₀ _ (by positivity)]
  exact (Odd.strictMono_pow (by decide : Odd 3)) hz

end CondensedApex.Half
