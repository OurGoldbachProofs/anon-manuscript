import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace Poisson.Props

def lo : ℚ := ((List.range 16).map fun i => (2:ℚ) / ((2*i+1:ℕ)*3^(2*i+1))).sum
def hi : ℚ := lo + 9/(4*33*3^33)
def J (l : ℚ) : ℕ → ℚ
  | 0 => l
  | n+1 => 1/(n+1:ℕ)-J l n
abbrev P := List ℚ
def sc (c : ℚ) (u : P) := u.map (c*·)
def change (u : P) : P :=
  (List.range u.length).map fun j =>
    (u.zipIdx.map fun (x,i) => x * (-2)^j * Nat.choose i j / 10^6).sum
def int (u : P) : ℚ := (u.zipIdx.map fun (x,i) => x/(i+1:ℕ)).sum
def dot (w u v : P) := int (prod w (prod u v))
def w : P := [1/4,-1/4]
def big : P := [1/2,-1/4]
def divR (L : ℚ) (u v : P) := 2*((prod w (prod u v)).zipIdx.map fun (x,i) => x*J L i).sum
def corner (L : ℚ) (q : P) : ℚ :=
  4*(q.zipIdx.map fun (x,i) => (q.zipIdx.map fun (y,j) =>
    x*y*(J L i+J L j)/(i+j+1:ℕ)).sum).sum
def linear (a o : ℚ) (d h : P) : ℚ :=
  dot d h [1+o*(4*a^2-2*a)/3,o*(1-4*a)/3,o/3]

def test (b k loss p t zmax : ℚ) (f₀ : P) (l₀ c₀ o₀ y₀ : ℚ)
    (h₀ g₀ : P) : Bool :=
  let f := change f₀
  let c := c₀/10^7
  let l := l₀/10^7
  let o := o₀/10^7
  let y := y₀/10^7
  let h := if h₀.isEmpty then sc c f else change h₀
  let g := sc 2 (change g₀)
  let H := 0::g
  let x := [1/2,-1/2]
  let v := dot w f f
  let mu := int (prod w f)
  let m2 := dot w f x
  let m3 := dot w f (prod x x)
  let vl := dot w h h
  let vh := dot big H H
  let V := vl+vh+2*l^2*v^2
  let pen := loss*(t*vl+(vh+2*l^2*v^2)/t)
  let e0 := linear (1/2) o w h + linear 1 o big H + 4*o*y/(45*42)
  let e2 := y/3*(4*mu*m3-2*(mu-m2)*m2)
  let a0 := 2*dot big H g+4/45*(o^2+y^2/42)
  let q := prod w (prod f f)
  let cap := c^2/(4*l)+l*v
  let var := vl-2*c*dot w h f+c^2*v+vh
  let z := p*cap+zmax
  decide (z < 1-p ∧ 0 ≤ zmax ∧ 0 ≤ var ∧ p*(1-p)*var ≤ zmax^2 ∧
    0 < t ∧ t ≤ 1 ∧ 0 < l ∧ 0 < p ∧ p < 1/2) &&
    [lo,hi].all fun r =>
      let E := e0-2*l*(mu*divR r f h+e2)
      let A := a0+divR r h h+l^2*corner r q
      decide (0 < b*k-1+2*b*E-A-b*((2-k)*V+pen)-2*b*(p+2*z-z^2/(1-p)))

theorem soThree : test (3/5) 2 (1/2) (16669242/10^8) (684/1000) 0
    [2902951,-11485,-82626,-224151] 12603 26056 (-3734) (-16667) [] [0] = true := by
  decide +kernel

theorem soTwo : test (4/7) 2 (1/2) (1257341/10^7) (592/1000) 0
    [3093234,-283859,-262037,-526593] 64517 154042 (-20946) (-54048) [] [0] = true := by
  decide +kernel

theorem uspThree : test (6/13) (5/2) 0 (16669127/10^8) 1 0
    [2918601,-18532,-102092,-262005] 12092 25034 (-2715) (-11586) [] [0] = true := by
  decide +kernel

theorem uspTwo : test (4/9) (5/2) 0 (1257253/10^7) 1 0
    [3137008,-399460,-290457,-551212] 64488 154069 (-16154) (-34182) [] [0] = true := by
  decide +kernel

theorem soHalf : test (1/2) 2 (1/2) (167945/10^7) (518/1000) (50524560/10^10)
    [3240803,-1107022,-156243,-336545] 111199 620292 175881 72078
    [241019,-70498,-6263,-12373] [64787,32181,18122,7451] = true := by
  decide +kernel

theorem uspHalf : test (2/5) (5/2) 0 (166652/10^7) 1 (49103477/10^10)
    [3275372,-1438586,-41407,-310038] 116058 641004 122932 51126
    [248928,-93956,878,-11684] [62118,24056,10099,3377] = true := by
  decide +kernel

#print axioms soThree
#print axioms soTwo
#print axioms soHalf
#print axioms uspThree
#print axioms uspTwo
#print axioms uspHalf
end Poisson.Props
