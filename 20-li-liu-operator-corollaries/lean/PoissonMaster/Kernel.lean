import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace PoissonMaster

/-- Integral of s^(p+i-1) (1-s)^l. -/
def beta (p : ℚ) (i : ℕ) : ℕ → ℚ
  | 0 => 1 / (p+i)
  | l+1 => beta p i l * (l+1 : ℕ) / (p+i+(l+1 : ℕ))

def moment (p : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => p * ((List.range (j+1)).map fun f =>
       if _h : f ≤ j then
         Nat.choose j f * moment p f * beta p (2*f) (2*(j+1-f)-1)
       else 0).sum
termination_by j => j

structure Term where
  i : ℕ
  j : ℕ
  t : ℕ
  n : ℚ

def block (j t : ℕ) (ns : List ℚ) : List Term :=
  ns.zipIdx.map fun (v,i) => ⟨i,j,t,v⟩

/-- Multiply the polynomial inside each (j,t) block before pairing. -/
def expand (d : List ℚ) (ts : List Term) : List Term :=
  (ts.filter fun u => u.i == 0).flatMap fun u =>
    let row := ts.filter fun v => u.j == v.j && u.t == v.t
    (List.range (row.length+d.length-1)).map fun i =>
      let val := (d.zipIdx.map fun (a,k) =>
          if k ≤ i then a*((row[i-k]?).map Term.n).getD 0 else 0).sum
      ⟨i,u.j,u.t,val⟩

/-- First integrate the parent total divided by the child total. -/
def link (p : ℚ) (u v : Term) : ℚ :=
  ((List.range (u.j+1)).map fun f =>
    ((List.range (v.t+1)).map fun e =>
      let m := 2*(u.j-f+v.t-e)
      let a := v.i+2*(f+v.j)
      let r := 2*(u.t+e)+1
      let z := 1+u.i+v.i+2*(u.j+v.j+v.t-e)
      (Nat.choose u.j f : ℚ) * Nat.choose (2*v.t) (2*e) * moment p (f+v.j) *
        beta p a m * beta p z r / r).sum).sum

def entry (p c k b : ℚ) (u v : Term) : ℚ :=
  let i := u.i+v.i+2*(u.j+v.j)
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  u.n * v.n * (moment p (u.j+v.j) * (b*k*beta p i (t+2)/z -
    beta p i (t+1)/(t+1 : ℕ)) + 2*b*c*link p u v)

def penalty (p : ℚ) (ds : List ℚ) (u v : Term) : ℚ :=
  let i := u.i+v.i+2*(u.j+v.j)
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  u.n * v.n * moment p (u.j+v.j) / z *
    (ds.zipIdx.map fun (val,l) => val * beta p (i+l) t).sum

def sum2 (f : Term → Term → ℚ) (ts : List Term) : ℚ :=
  (ts.map fun u => (ts.map (f u)).sum).sum

def surplus (c k b : ℚ) (d pen : List ℚ) (ts : List Term) : ℚ :=
  sum2 (entry (c*c) c k b) (expand d ts) - b/2 * sum2 (penalty (c*c) pen) ts

end PoissonMaster
