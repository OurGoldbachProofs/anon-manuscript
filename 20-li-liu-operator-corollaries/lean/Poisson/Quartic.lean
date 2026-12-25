import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
namespace Poisson.Quartic

def low (a : ℚ) : ℚ :=
  ((List.range 30).map fun i => 2*a^(2*i+1)/(2*i+1:ℕ)).sum
def ends (a : ℚ) : List ℚ := [low a,low a+2*a^61/(61*(1-a^2))]
def harm (n : ℕ) : ℚ := ((List.range n).map fun i => (1:ℚ)/(i+1:ℕ)).sum

def v : ℚ := 1/32
def w : ℚ := 3/32
def power (z : ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n+1 => prod [z,1] (power z n)

def face (i j a b : ℕ) (L T : ℚ) : ℚ :=
  let k := a+j+b
  let r : ℚ := 1-k/4
  let G := (([0,T-2*L,-L,-2*L] : List ℚ)[k]?).getD 0
  let p := prod (power 0 (i-a)) (prod (power (1/4) (a+j-b)) (power (1/2) b))
  if 4 ≤ k then 0 else
  (-1)^(a+b)*Nat.choose i a*Nat.choose j b*(p.zipIdx.map fun (u,t) =>
    let n := i+j+t-1
    u*r^n*(G-harm n)/Nat.factorial n).sum

def average (i j : ℕ) (L T : ℚ) : ℚ :=
  ((List.range (i+1)).map fun a =>
    ((List.range (j+1)).map fun b => face i j a b L T).sum).sum/(v^i*w^j)

def rows : List (ℕ × ℕ) := [(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(4,0)]
def lows : List ℚ := [1205826,1658294,1523167,2351891,6666215,2087082,4519190,3526953]

theorem boxes :
    (rows.zip lows).all (fun ((i,j),l) =>
      (ends (1/3)).all fun L => (ends (1/2)).all fun T =>
        let a := average i j L T * 10^6
        decide (l < a ∧ a < l+1)) = true := by decide +kernel

def coefficients (a g d s : ℚ) : List ℚ :=
  [-2*a*(1+2*d*v),-2*g,-a^2-2*d-4*d^2*v,-2*a*g,-g^2,-2*a*d,-2*g*d,-d^2].map (s*·)

def weight (r : ℕ × ℕ) : ℚ :=
  Nat.factorial r.1 * Nat.factorial r.2 * v^r.1 * w^r.2

def parent (cs : List ℚ) (f : ℚ) (i j : ℕ) : ℚ :=
  if i+j = 0 then f else
  ((rows.zip (cs.zip lows)).map fun (r,c,l) =>
    if r = (i,j) then f*c*(if f*c < 0 then l+1 else l)/10^6 else 0).sum

def test (b k loss p₀ a₀ g₀ d₀ s₀ t₀ : ℚ) : Bool :=
  let a := a₀/1000
  let g := g₀/1000
  let d := d₀/1000
  let t := t₀/1000
  let s := s₀/10^7
  let p := p₀/10^7
  let m := 1+a^2*v+g^2*w+2*d^2*v^2
  let z := p*s*m
  let c := coefficients a g d s
  let D := ((rows.zip (c.zip lows)).map fun (r,f,l) =>
    let E := (if r.1 = 0 then 0 else parent c f (r.1-1) r.2) +
      (if r.2 = 0 then 0 else parent c f r.1 (r.2-1))
    let fee := if r.1 + 2*r.2 ≤ 2 then t else 1/t
    weight r * (2*b*E - f^2*((l+1)/10^6 + b*(2-k+loss*fee)))).sum
  decide (0 < p ∧ p < 1/2 ∧ 0 < s ∧ 0 < z ∧ z < 1-p ∧ 0 < t ∧ t ≤ 1 ∧
    0 < b*k-1+D-2*b*(p+2*z-z^2/(1-p)))

theorem soThree : test (3/5) 2 (1/2) 1667684 (-3710) (-2527) 7477 20054 555 = true := by
  decide +kernel
theorem soTwo : test (4/7) 2 (1/2) 1258352 (-2979) (-2196) 3729 83466 505 = true := by
  decide +kernel
theorem uspThree : test (6/13) (5/2) 0 1667672 (-3761) (-2505) 7617 19682 551 = true := by
  decide +kernel
theorem uspTwo : test (4/9) (5/2) 0 1258202 (-3062) (-2159) 3871 81778 497 = true := by
  decide +kernel

theorem expansion (X Y a g d : ℝ) :
    let V : ℝ := 1/32
    let W : ℝ := 3/32
    1+a^2*V+g^2*W+2*d^2*V^2-(1+a*X+g*Y+d*(X^2-V))^2 =
      -2*a*(1+2*d*V)*X-2*g*Y+(-a^2-2*d-4*d^2*V)*(X^2-V)
      -2*a*g*X*Y-g^2*(Y^2-W)-2*a*d*(X^3-3*V*X)
      -2*g*d*(X^2-V)*Y-d^2*(X^4-6*V*X^2+3*V^2) := by dsimp; ring

#print axioms boxes
#print axioms soThree
#print axioms soTwo
#print axioms uspThree
#print axioms uspTwo
#print axioms expansion
end Poisson.Quartic
