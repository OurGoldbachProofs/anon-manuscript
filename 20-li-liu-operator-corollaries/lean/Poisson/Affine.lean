import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace Poisson.Affine

def c : ℚ := 43/100
def p : ℚ := c*c

def rise : ℕ → ℚ
  | 0 => 1
  | n+1 => (p+n)*rise n

def approx (d : ℚ) (i j : ℕ) : ℚ :=
  ((List.range 10).map fun a => ((List.range (10-a)).map fun b =>
    (2*c*d)^a * d^(2*b) * beta p (i+a+2*b) j /
    (Nat.factorial a * (Nat.factorial b : ℚ) * rise (a+2*b))).sum).sum

def encloses (v lo hi : ℚ) : Bool :=
  let t := 2*c*v+v*v/2
  let e := 3*t^10/(p*Nat.factorial 10)
  let g := approx (-v) 0 1
  let a := (2+c)*approx (-v) 0 2-v/3*approx (-v) 0 3-approx (-v) 2 0/2
  decide (0 ≤ v ∧ v < c ∧ t < 1 ∧ e < g ∧ 5*e < a-g ∧
    lo < (g-e)/(2*(a-g+5*e)) ∧ (g+e)/(2*(a-g-5*e)) < hi)

theorem slopes :
    encloses 0 (42581/100000) (42582/100000) = true ∧
    encloses (1/5) (42046/100000) (42047/100000) = true := by decide +kernel
#print axioms slopes
end Poisson.Affine
