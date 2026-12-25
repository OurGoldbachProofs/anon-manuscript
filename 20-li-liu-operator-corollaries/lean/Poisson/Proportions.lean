import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace Poisson.Proportions

def low : ℚ := ((List.range 12).map fun i => (2:ℚ) / ((2*i+1:ℕ)*3^(2*i+1))).sum
def high : ℚ := low + 9/(4*25*3^25)

def J (l : ℚ) : ℕ → ℚ
  | 0 => l
  | n+1 => 1/(n+1:ℕ)-J l n

def prod (f g : List ℚ) : List ℚ :=
  (List.range (f.length+g.length-1)).map fun i =>
    (f.zipIdx.map fun (a,j) => if j ≤ i then a*g[i-j]?.getD 0 else 0).sum

def changeVar (f : List ℚ) : List ℚ :=
  (List.range f.length).map fun j =>
    (f.zipIdx.map fun (a,i) => a * (-1)^j * Nat.choose i j / 2^i).sum

def integral (q : List ℚ) : ℚ := (q.zipIdx.map fun (x,i) => x/(i+1:ℕ)).sum

def lower (f : List ℚ) (b k loss u l logTwo : ℚ) : ℚ :=
  let g := changeVar f
  let w := [1/4,-1/4]
  let q := prod w (prod g g)
  let mu := integral (prod w g)
  let v := integral q
  let z := v + 2*l^2*v^2
  let a := 2*(q.zipIdx.map fun (x,i) => x*J logTwo i).sum
  let t := 4*(q.zipIdx.map fun (x,i) => (q.zipIdx.map fun (y,j) =>
    x*y*(J logTwo i+J logTwo j)/(i+j+1:ℕ)).sum).sum
  let d := a + l^2*t + 4*b*l*mu*a + b*(loss+2-k)*z
  (b*k-1+2*b*u*mu-u^2*d)/(2*b*(1+2*u*(l*v+1/(4*l))))

def test (f : List ℚ) (b k loss u l w : ℚ) : Bool :=
  [low,high].all fun t => decide (w < lower f b k loss u l t)

def f₁ : List ℚ := [1,-67/100,307/100,-466/100]
def f₂ : List ℚ := [1,-147/100,580/100,-926/100]

theorem mixed :
    test f₁ (3/5) 2 (1/2) (78/10000) (148/100) (166692/1000000) = true ∧
    test f₂ (4/7) 2 (1/2) (547/10000) (154/100) (12572/100000) = true := by
  decide +kernel

theorem symplectic :
    test f₁ (6/13) (5/2) 0 (755/100000) (147/100) (166691/1000000) = true ∧
    test f₂ (4/9) (5/2) 0 (555/10000) (152/100) (12571/100000) = true := by
  decide +kernel

def third (f : List ℚ) (b k loss w : ℚ) : Bool :=
  let g := f.map fun x => x/1000
  let a := prod [0,1,-1] (prod g g)
  let v := integral (0::a)
  let mu := integral (prod [0,1,-1] g)
  let d := 2*b*mu - integral a - b*(loss+2-k)*v - 2*b*w*(1-v)
  decide (0 < v ∧ v < 1 ∧ 0 < w ∧ w < 1/2 ∧
    0 < d ∧ 16*b^2*w*(1-w)*v < d^2)

theorem half :
    third [496,-853,1115,-871,287] (1/2) 2 (1/2) (14130/1000000) = true ∧
    third [399,-422,388,-245,72] (2/5) (5/2) 0 (13783/1000000) = true := by
  decide +kernel

#print axioms mixed
#print axioms symplectic
#print axioms half
end Poisson.Proportions
