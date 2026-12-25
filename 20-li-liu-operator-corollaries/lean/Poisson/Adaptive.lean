import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
namespace Poisson.Adaptive

def U : ℕ := 100000000000
def N : ℕ := 4096
def L : ℕ := 219425000000
def d : ℕ := L - 2*U - 59000000
def up (a b : ℕ) := (a+b-1)/b

def nr (n : ℕ) : ℕ → ℕ
  | 0 => N*U*U*5
  | k+1 => let t := nr n k; (t+n/t)/2

/-- Lower square root by Newton iteration, independently tested in the price. -/
def cost (k h v t : ℕ) : ℕ :=
  if 4*k*k*t ≤ v*U^3 then up (U^2*v) (N*k)
  else
    let rad := v*U*t*U*U
    let z := nr rad 14
    if z*z ≤ rad then up (4*U*(v*U*h+t*k-z)) (N*(4*k*h-U^2)) else 0

structure Acc where
  ok : Bool
  D : ℕ
  W : ℕ

def step (a : Acc) (i : ℕ) : Acc :=
  let j := N/2-i
  let r := N-j
  let W := a.W
  let K := L + min (U*23/100) ((d*r*r-(a.D*N*N+17*U*N/100))/(j*r))
  let H := L+d*(j-1)/(r+1)
  let A := W+W/(2*j)
  let B := up (47*U*j) (200*r)
  let k := K-up (A*B) U
  let h := H-B
  let P := cost K H r (j*W)
  let Q := cost K H (r+1) (j*W-W/2)
  let R := cost k h r (j*W)
  let S := cost k h (r+1) (j*W-W/2)
  let y := max P Q
  let z := max R S
  let w := if j = 1 then W else up ((z-y)*N*200) (47*(j-1)^2)
  let delta := if 2*j*w > W then 0 else w
  let p := if 2*j*w > W then max y z else y
  let D := a.D+up p N
  let rhs := (K-L)*j*r
  let check := decide (0 < min (min P Q) (min R S) ∧
      100*U < 47*min k h ∧ 2*j*delta ≤ W ∧ y ≤ p ∧
      200*N*z ≤ 200*N*p+47*(j-1)^2*delta ∧
      rhs+a.D*N*N ≤ d*r*r ∧
      rhs+D*N*N ≤ d*r*r+2*d*r+(K-L)*(N-2*j))
  ⟨a.ok && check, D, W+delta⟩

def run : Acc := (List.range (N/2)).foldl step ⟨true,0,U⟩

theorem grid : run.ok = true ∧ run.D ≤ d ∧
    (47/100 : ℚ)^2 < 192*(59/100000)*(8777/4000-47/200) ∧
    (1:ℚ)/(2*(8777/4000-1)) = 2000/4777 ∧ (41867/100000:ℚ) < 2000/4777 := by
  decide +kernel

#print axioms grid
end Poisson.Adaptive
