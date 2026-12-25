import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Fast

/-- All beta denominators for the mixed trial divide D. -/
def a : ℕ := 54^2
def b : ℕ := 125^2

def rising (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => rising i n * (a + b*(i+n))

def D : ℕ := rising 0 40
def fac : ℕ := Nat.factorial 10
def be (i n : ℕ) : ℕ := D / rising i (n+1) * b^(n+1) * Nat.factorial n

/-- Joint power-sum moments multiplied by rising 1 (2*j+3*k-1). -/
def raw (j k : ℕ) : ℕ :=
  if j+k = 0 then 1 else
  ((List.range (j+1-(if j = 0 then 0 else 1))).map fun f =>
    ((List.range (k+1-(if j = 0 then 1 else 0))).map fun g =>
      if _h : f+g < j+k then
        let m := 2*(j-f)+3*(k-g)-1
        Nat.choose (j-1) f * Nat.choose (k-(if j = 0 then 1 else 0)) g *
        raw f g * (if f+g = 0 then 1 else a) * b^m * Nat.factorial m
      else 0).sum).sum
termination_by j+k

def mom (j k : ℕ) : ℕ := raw j k * (D / rising 1 (2*j+3*k-1))

def edge (u v : Term) : ℕ :=
  ((List.range (u.j+1)).map fun f =>
    ((List.range (u.k+1)).map fun g =>
      ((List.range (v.t+1)).map fun e =>
        let m := 2*(u.j-f+v.t-e)+3*(u.k-g)
        let i := v.i+2*(f+v.j)+3*(g+v.k)
        let r := 2*(u.t+e)+1
        let z := 1+weight u v+2*(v.t-e)
        Nat.choose u.j f * Nat.choose u.k g * Nat.choose (2*v.t) (2*e) *
          mom (f+v.j) (g+v.k) * be i m * be z r * (fac/r)).sum).sum).sum

def mass (u v : Term) : ℕ :=
  let t := 2*(u.t+v.t)+1
  mom (u.j+v.j) (u.k+v.k) * be (weight u v) t * (fac/t)

def centre (u v : Term) : ℕ :=
  let t := 2*(u.t+v.t)+2
  mom (u.j+v.j) (u.k+v.k) * be (weight u v) t * (fac/((2*u.t+1)*(2*v.t+1)))

def charge (pen : List ℚ) (u v : Term) : ℤ :=
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  (mom (u.j+v.j) (u.k+v.k) * (fac/z) : ℕ) *
    (pen.zipIdx.map fun (q,l) => q.num * (be (weight u v + l) t : ℤ)).sum

def bil (f : Term → Term → ℤ) (ts : List Term) : ℤ :=
  (ts.map fun u => u.n.num * (ts.map fun v => v.n.num * f u v).sum).sum

def mixed (band : ℚ) (d pen : List ℚ) (ts : List Term) : ℚ :=
  let us := expand d ts
  let g : ℚ := bil (fun u v => mass u v) us
  let e : ℚ := bil (fun u v => edge u v) us
  let k : ℚ := bil (fun u v => centre u v) us
  let l : ℚ := bil (charge pen) ts
  (band*(2*k+2*54/125*e/D-l/2)-g)/(D^2*fac : ℕ)

end Poisson.Fast
