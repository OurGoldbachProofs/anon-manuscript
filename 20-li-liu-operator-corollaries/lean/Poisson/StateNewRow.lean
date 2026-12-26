import Poisson.StatePacket
import Poisson.StateBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
namespace Poisson.Events

/-- Intersection test for a squarefree Hermite coefficient of a product. -/
def unmatched (r s : List ℕ) : List ℕ → Bool
  | [] => r == s
  | t::ts => (r.contains t && unmatched (r.erase t) s ts) ||
             (s.contains t && unmatched r (s.erase t) ts)

def restricted := indices.zipIdx.filter fun (_,i) => i != 45
def chargedPairs (js : List ℕ) :=
  restricted.flatMap fun (r,i) =>
    (restricted.filter fun (s,j) => decide (i ≤ j) && unmatched r s js).map fun (_,j) => (i,j)

theorem labelChecks :
    restricted.length = 64 ∧ indices[45]! = [1,5] ∧
    costs = [2,3,4,5,6,8,10,12] ∧
    (8+3:ℕ) ≤ 12 ∧ 6+3+3 ≤ 12 ∧ 6+6 ≤ 12 ∧
    12 < 8+3+6 ∧ 12 < 6+12 ∧
    chargedPairs [1,4,5] = [(18,25),(31,42)] ∧
    chargedPairs [4,7] = [(9,58)] ∧
    ([18,25,31,42,9,58,63].map fun i => indices[i]!) =
      [[5],[1,4],[0,5],[0,1,4],[4],[7],[1,1,4]] := by decide +kernel

/-- The remaining diagonal entries have no correlations. -/
theorem restrictedPSD (a b c d e f w : ℝ) (hw : w^2 = 1) :
    0 ≤ a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + 2*w*(a*b+c*d+e*f) := by
  have h : a^2 + b^2 + c^2 + d^2 + e^2 + f^2 + 2*w*(a*b+c*d+e*f) =
      (a+w*b)^2 + (c+w*d)^2 + (e+w*f)^2 := by
    linear_combination -(b^2+d^2+f^2)*hw
  rw [h]
  positivity

/-- The extra coordinate x*a enters through a*v. -/
theorem extraSquare (a x z d w : ℝ) (hw : w^2 = 1) :
    let v := x+a*z
    let u := z+d
    (1-w)*(32*v-a*z)^2 + (1+w)*(a*z)^2 + 16*(1-w)*(8*u-z)^2 +
      8*(4*(w*z-d)-a*v)^2 =
      1024*(1-w)*(v^2+u^2) - 64*a*z*v + 2*(a*z)^2 - 256*z*u +
      16*z^2 + 128*(z^2+d^2) + 64*d*a*v + 8*(a*v)^2 + 240*w*z^2 := by
  dsimp only
  linear_combination (128*z^2)*hw

theorem signedDrop (t : ℝ)
    (h : 0 ≤ 1024*(4-t)-64+2-256+16+128*2+8*(1+3)) :
    2*((1:ℝ)*1+1*1) = 4 ∧ t ≤ 4-7/512 ∧ (4-7/512:ℝ) < 4 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  linarith only [h]

#print axioms restrictedPSD
#print axioms extraSquare
#print axioms signedDrop
#print axioms labelChecks
end Poisson.Events
