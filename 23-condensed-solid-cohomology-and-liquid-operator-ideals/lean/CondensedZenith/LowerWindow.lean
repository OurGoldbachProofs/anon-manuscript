import CondensedZenith.LowerTree
import CondensedApex.HalfBridge

/-! Matching four-term upper certificate for the unequal weights.
The exact operator price is also bounded by every real four-term price. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.OperatorIdeals.C1
open CondensedApex.Half
open Finset

def pattern (i j : I) := H i j

lemma gram : Signs pattern := by
  refine ⟨by decide,fun i j => (absH i j).le,?_,?_⟩
  all_goals
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_four,pattern,H,CondensedAnalytic.OperatorIdeals.Lower.basis]

def inputs : I → Vec := ![![0,0,1,-1],![0,1,0,0],![0,1,1,1],![1,0,0,0]]
def outputs : I → Vec := ![![0,0,1,-1],![0,2,-1,-1],![1,-1,0,0],![1,1,1,1]]
def priceUp : Vec := ![158740105197/10^11,138786663474/10^11,
  215278615922/10^11,252174003074/10^11]

lemma exhibit : frame inputs outputs := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four,inputs,outputs,H]

def claim (x y : I → Vec) := ∑ i, root (bill (x i) (y i))
def ceiling : ℝ := 764979387667/10^11

lemma exampleBound : claim inputs outputs ≤ ceiling := by
  have h (i : I) : root (bill (inputs i) (outputs i)) ≤ priceUp i := by
    apply component
    rewrite [mass_rank]
    fin_cases i <;>
      norm_num [lengthV,lift,wt,rad,Fin.sum_univ_four,inputs,outputs,priceUp]
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq
    (by norm_num [Fin.sum_univ_four,priceUp,ceiling])

lemma frameWeights {x y : I → Vec} (h : frame x y) (i j : I) :
    ∑ k, lift (x k) i * lift (y k) j = rad i ^ 2 * rad j ^ 2 * pattern i j := by
  rw [pattern,← h i j,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold lift wt
  ring

lemma claimEq (x y : I → Vec) :
    claim x y = ∑ i, root ((∑ j, |lift (x i) j|)*(∑ j, |lift (y i) j|)) := by
  simp only [claim,bill,mass_rank,lengthV]

lemma upperPrice {x y : I → Vec} (h : frame x y) :
    nu ((rightMap indices pattern rad).comp (leftMap indices rad)) (1/3) ≤ claim x y ^ 3 := by
  rw [claimEq]
  exact product_price indices (fun i => lift (x i)) (fun i => lift (y i)) (frameWeights h)

/-- The quotient here uses both infima in the denominator. -/
theorem upperWindow : quotient indices pattern rad rad < 103403126/10^8 := by
  refine ratio indices gram (fun i => (radPos i).le) (fun i => (radPos i).le)
    (fun i => lift (inputs i)) (fun i => lift (outputs i)) (frameWeights exhibit) ?_
  rw [← claimEq]
  refine ((Odd.strictMono_pow (by decide : Odd 3)).monotone exampleBound).trans_lt ?_
  norm_num [Fin.sum_univ_four,rad,ceiling]

end CondensedZenith.Anisotropic
