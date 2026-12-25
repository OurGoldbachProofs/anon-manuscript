import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace UniversalTwoTorsion.Certificate

def c : ℚ := 43/100
def p : ℚ := c*c
def x₀ : ℚ := 83791/200000
def b : ℚ := 1047387/2297387

/-- Integral of s^(p+i-1) (1-s)^r on the unit interval. -/
def B (i : ℕ) : ℕ → ℚ
  | 0 => 1/(p+i)
  | r+1 => B i r * (r+1:ℕ) / (p+i+(r+1:ℕ))

/-- Conditional moments of the sum of squared jumps divided by s².
    Only moments 0, 1 and 2 occur in the tape. -/
def moment : ℕ → ℚ
  | 0 => 1
  | 1 => p * B 0 1
  | _+2 => p * (B 0 3 + (p * B 0 1) * B 2 1)

structure Term where
  i : ℕ
  j : ℕ
  t : ℕ
  coeff : ℚ

def tape : List Term := [
  ⟨0,0,0,100000⟩, ⟨1,0,0,-93203⟩, ⟨2,0,0,-291323⟩, ⟨3,0,0,1419676⟩,
  ⟨4,0,0,-2797520⟩, ⟨5,0,0,2618350⟩, ⟨6,0,0,-955811⟩,
  ⟨0,1,0,112149⟩, ⟨1,1,0,-309882⟩, ⟨2,1,0,375345⟩, ⟨3,1,0,-175949⟩,
  ⟨0,0,1,-1412⟩, ⟨1,0,1,-1740⟩, ⟨2,0,1,-1742⟩]

def W (i r : ℕ) : ℚ := B i r + 2 * B (i+1) r + B (i+2) r

/-- Directional creation term, including both (1+s) multipliers.
    In this tape j,t ∈ {0,1}, so all surviving binomial coefficients are one. -/
def edge (u v : Term) : ℚ :=
  c * ((List.range (u.j+1)).map fun h =>
    ((List.range (v.t+1)).map fun a =>
      let m := 2*(u.j-h+v.t-a)
      let l := v.i+2*(h+v.j)
      let r := 2*(u.t+a)+1
      let i := 1+u.i+v.i+2*(u.j+v.j+v.t-a)
      moment (h+v.j) / r *
        (B l m * (B i r + B (i+1) r) + B (l+1) m * (B (i+1) r + B (i+2) r))
    ).sum).sum

def entry (u v : Term) : ℚ :=
  let i := u.i+v.i+2*(u.j+v.j)
  let t := 2*(u.t+v.t)
  let d : ℚ := ((2*u.t+1)*(2*v.t+1) : ℕ)
  let mass := W i (t+1) / (t+1:ℕ)
  let gain := (2*W i (t+2) - (2*B (i+2) t + B (i+3) t - B (i+4) t)/2) / d
  u.coeff * v.coeff * (moment (u.j+v.j) * (b*gain - mass) + 2*b*edge u v)

def surplus : ℚ := (tape.map fun u => (tape.map (entry u)).sum).sum

theorem exactSurplus :
    surplus = (16930661926747377379954113082807922027004158591703922331100086316014597584621447718570000 : ℚ) /
      689603929963629338827100244555790449681157744630256887785415757155579438280101290687 := by
  decide +kernel

#print axioms exactSurplus

theorem threshold :
    0 < b ∧ b < 2*x₀/(1+2*x₀) ∧ x₀ < 7/16 ∧ 0 < surplus := by
  decide +kernel

#print axioms threshold
end UniversalTwoTorsion.Certificate
