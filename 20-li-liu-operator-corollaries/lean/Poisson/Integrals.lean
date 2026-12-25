import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
namespace Poisson.Integrals

abbrev Poly := List ℚ
def mul (u : ℚ) (p : Poly) := p.map (u*·)
def pad (n : ℕ) (p : Poly) := List.replicate n 0 ++ p
def plus (u v : Poly) := (List.range (max u.length v.length)).map fun i =>
  u[i]?.getD 0 + v[i]?.getD 0
def total (p : List Poly) := p.foldl plus []
def power (a : ℚ) (n : ℕ) : Poly :=
  (List.range (n+1)).map fun j => (-1)^j*(Nat.choose n j:ℚ)*a^(n-j)
def rev (p : Poly) (h : ℚ) :=
  total (p.zipIdx.map fun (x,i) => mul x (power h i))
def diff (p : Poly) := p.tail.zipIdx.map fun (x,i) => x*(i+1:ℕ)

def homog (a b d : ℤ) : List ℤ → List ℤ
  | [] => []
  | x::xs =>
    let n := xs.length
    let v := homog a b d xs
    let w := List.zipWith (· + ·) ((v.map (a*·)) ++ [0]) (0::(v.map (b*·)))
    w.zipIdx.map fun (y,i) => y+x*d^n*Nat.choose n i

def positive (q : Poly) (a b d scale : ℤ) : Bool :=
  let z := mul (scale:ℚ) q
  z.all (fun x => x.den == 1) && (homog a b d (z.map Rat.num)).all (fun x => decide (0 < x))

def antideriv (q : Poly) (p x : ℚ) : ℚ :=
  (q.zipIdx.map fun (u,i) => u*x^(i+1)/(p+i+1)).sum
def weighted (q : Poly) (p x : ℚ) : ℚ :=
  (q.zipIdx.map fun (u,i) => u*x^i/(p+i)).sum
def ends (q r : Poly) (p a : ℚ) : ℚ × ℚ :=
  (antideriv q p (1/2),antideriv r 0 (1/2)-antideriv r 0 a-antideriv q p a)

def scale : ℕ := 10^24
def root (m n a b k : ℕ) : Bool :=
  let t := a^m*scale^n
  decide (k^n*b^m ≤ t ∧ t < (k+1)^n*b^m)
def val (r : ℕ) : ℚ := (r:ℚ)/scale
def bound (u : ℚ × ℚ) (r t : ℕ) (lo : Bool) :=
  let eval := fun (x : ℚ) (z : ℕ) => x*val (z + if decide (x < 0) == lo then 1 else 0)
  eval u.1 r+eval u.2 t

abbrev Key := ℕ × ℕ
def phi (us : List Term) (j k : ℕ) : Poly :=
  total ((us.filter fun u => u.j==j && u.k==k).map fun u =>
    pad u.i (mul (u.n/(10^10*(2*u.t+1:ℕ))) (power 1 (2*u.t))))
def row (p : ℚ) (es : List (Key × Poly)) (j k : ℕ) : Poly :=
  total (es.map fun ((u,v),f) =>
    pad (2*u+3*v) (mul (moment p (u+j) (v+k)) f))
def square (es : List (Key × Poly)) (rs : List Poly) :=
  total ((es.zip rs).map fun (((u,v),f),g) => pad (2*u+3*v) (prod f g))

def smallEdge (c p a : ℚ) (v : Poly) : ℚ :=
  c*(v.zipIdx.map fun (x,i) => (v.zipIdx.map fun (y,j) =>
    ((List.range (i+1)).map fun k =>
      x*y*Nat.choose i k*a^(i+j+2)*Nat.factorial k /
      ((List.range (k+3)).map fun l => p+(i+j-k+l:ℕ)).prod).sum).sum).sum

theorem primitive (w : ℝ) (i : ℕ) (h : 0 < w) :
    w + i + 1 ≠ 0 ∧ (w+i+1)/(w+i+1) = 1 := by
  have hg : 0 < w+i+1 := by positivity
  exact ⟨hg.ne', div_self hg.ne'⟩

theorem twoSides (u v w : ℝ) (hw : w^2 = 1) :
    (1-w/2)*(u-w*v)^2 =
      (1-w/2)*(u^2+v^2)-2*w*u*v+u*v := by
  linear_combination ((1-w/2)*v^2+u*v)*hw

theorem reserve (L M P A : ℝ) (h : 0 ≤ 2*(P-A)-4*L+2*M) :
    A ≤ P-(2*L-M) := by linarith only [h]
#print axioms primitive
#print axioms twoSides
#print axioms reserve
end Poisson.Integrals
