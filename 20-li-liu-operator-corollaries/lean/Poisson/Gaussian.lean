import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
namespace Poisson.Gaussian

/-- A contraction paired against two threshold rows costs at most
    the sum of their squared norms. -/
theorem rowBound (a b c : ℝ) (h : c^2 ≤ a*b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*c ≤ a+b := by
  by_contra! H
  nlinarith only [h, sq_nonneg (a-b), mul_pos (sub_pos.mpr H)
    (show 0 < 2*c+(a+b) by linarith)]

theorem polynomial (x u : ℝ) :
    let r := 1-x*(1+u)
    r*(1+r)*(1+x*(1-u)) =
      2+(-1-5*u)*x+(-2+2*u+4*u^2)*x^2+(1+u-u^2-u^3)*x^3 := by
  dsimp
  ring

theorem positiveKernel (x u : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/2)
    (hv : u ≤ 1) :
    let r := 1-x*(1+u)
    0 ≤ (1-u)*r*(1+r)*(1+x*(1-u)) := by
  have t : 0 ≤ 1-x*(1+u) := by nlinarith
  have v : 0 ≤ 1-u := by linarith
  dsimp
  positivity

def p : ℚ := 1/4
def powers : List (List ℚ) := [[2],[-1,-5],[-2,2,4],[1,1,-1,-1]]
def integrals : List ℚ := powers.map fun f =>
  (f.zipIdx.map fun (z,i) => z*p*beta p i 1).sum
def G : ℚ := ((List.range 2).map fun i =>
  ((List.range 2).map fun j => beta p 0 (i+j+1)).sum).sum
def U : ℚ := ((List.range 2).map fun i =>
  ((List.range 2).map fun j => (2+1/(i+2:ℕ):ℚ)*beta p 0 (i+j+2)).sum).sum
def cost : ℚ := (297302/10^6)*((List.range 17).map fun i =>
  let z : ℚ := if i = 16 then 2 else (Nat.choose (2*i) i : ℚ)/4^i
  z/2^i*(integrals.zipIdx.map fun (v,j) => v/(2^j*(7/4+(i+j:ℕ):ℚ))).sum).sum

theorem upper :
    integrals = [8/5,-56/45,-752/585,128/153] ∧
    G = 6736/585 ∧ U = 254272/9945 ∧
    (1/2:ℚ)^7 < (297302/10^6:ℚ)^4 ∧ 0 < cost ∧ cost < 223522/10^6 ∧
    G < (2*(4163/10000)/(1+2*(4163/10000))-1/10^10)*(U-cost) ∧
    (1000/2409:ℚ) < 4163/10000 ∧ (4163/10000:ℚ) < 417/1000 := by
  decide +kernel

#print axioms rowBound
#print axioms polynomial
#print axioms positiveKernel
#print axioms upper
end Poisson.Gaussian
