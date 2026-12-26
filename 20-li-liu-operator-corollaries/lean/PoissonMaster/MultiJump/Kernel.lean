import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace PoissonMaster.MultiJump

/-- Compare the normalized integer fields. This avoids reduction through
the proofs of coprimality when checking large equal fractions. -/
@[instance_reducible] def fieldEquality : DecidableEq ℚ :=
  fun x y => decidable_of_iff (x.num = y.num ∧ x.den = y.den)
    ⟨fun h => Rat.ext h.1 h.2, fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

attribute [scoped instance high] fieldEquality

def beta (p : ℚ) (i : ℕ) : ℕ → ℚ
  | 0 => 1 / (p+i)
  | l+1 => beta p i l * (l+1 : ℕ) / (p+i+(l+1 : ℕ))

def moment (p : ℚ) (j k : ℕ) : ℚ :=
  if j+k = 0 then 1 else
  p * ((List.range (j+1-(if j = 0 then 0 else 1))).map fun f =>
    ((List.range (k+1-(if j = 0 then 1 else 0))).map fun g =>
      if _h : f+g < j+k then
        Nat.choose (j-1) f * Nat.choose (k-(if j = 0 then 1 else 0)) g *
        moment p f g * beta p (2*f+3*g) (2*(j-f)+3*(k-g)-1)
      else 0).sum).sum
termination_by j+k

structure Term where
  i : ℕ
  j : ℕ
  k : ℕ
  t : ℕ
  n : ℚ
  deriving DecidableEq

def block (j k t : ℕ) (ns : List ℚ) : List Term :=
  ns.zipIdx.map fun (v,i) => ⟨i,j,k,t,v⟩

def prod (f g : List ℚ) : List ℚ :=
  (List.range (f.length+g.length-1)).map fun i =>
    (f.zipIdx.map fun (a,j) => if j ≤ i then a*g[i-j]?.getD 0 else 0).sum

def expand (d : List ℚ) (ts : List Term) : List Term :=
  (ts.filter fun u => u.i == 0).flatMap fun u =>
    let row := ts.filter fun v => u.j == v.j && u.k == v.k && u.t == v.t
    block u.j u.k u.t (prod d (row.map Term.n))

def weight (u v : Term) := u.i+v.i+2*(u.j+v.j)+3*(u.k+v.k)

def link (p : ℚ) (u v : Term) : ℚ :=
  ((List.range (u.j+1)).map fun f =>
    ((List.range (u.k+1)).map fun g =>
      ((List.range (v.t+1)).map fun e =>
        let m := 2*(u.j-f+v.t-e)+3*(u.k-g)
        let a := v.i+2*(f+v.j)+3*(g+v.k)
        let r := 2*(u.t+e)+1
        let z := 1+weight u v+2*(v.t-e)
        (Nat.choose u.j f : ℚ) * Nat.choose u.k g * Nat.choose (2*v.t) (2*e) *
          moment p (f+v.j) (g+v.k) * beta p a m * beta p z r / r).sum).sum).sum

def entry (p c k b : ℚ) (u v : Term) : ℚ :=
  let i := weight u v
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  u.n * v.n * (moment p (u.j+v.j) (u.k+v.k) * (b*k*beta p i (t+2)/z -
    beta p i (t+1)/(t+1 : ℕ)) + 2*b*c*link p u v)

def penalty (p : ℚ) (ds : List ℚ) (u v : Term) : ℚ :=
  let i := weight u v
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  u.n * v.n * moment p (u.j+v.j) (u.k+v.k) / z *
    (ds.zipIdx.map fun (val,l) => val * beta p (i+l) t).sum

def sum2 (f : Term → Term → ℚ) (ts : List Term) : ℚ :=
  (ts.map fun u => (ts.map (f u)).sum).sum

def surplus (c k b : ℚ) (d pen : List ℚ) (ts : List Term) : ℚ :=
  sum2 (entry (c*c) c k b) (expand d ts) - b/2 * sum2 (penalty (c*c) pen) ts
end PoissonMaster.MultiJump
