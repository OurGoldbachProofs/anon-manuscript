import Poisson.Integrals
import Poisson.Matrix
import Poisson.Side
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.EvenKernel

abbrev Tape := List ℤ
abbrev Tag := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Shape := Tag × ℕ × Tape
abbrev Mark := Tag × Tape
def X : ℤ := (2^6144:ℕ)
def Z : ℤ := (2^3584:ℕ)
def ev (x : ℤ) (f : Tape) := f.foldr (fun y r => y+x*r) 0
def size (f : Tape) := (f.map Int.natAbs).sum
def rat (f : Tape) (d : ℕ) := f.map fun x => (x:ℚ)/d
def wgt (k : Tag) := 2*k.1+3*k.2.1+4*k.2.2.1+5*k.2.2.2.1+6*k.2.2.2.2
def join (u v : Tag) : Tag := (u.1+v.1,u.2.1+v.2.1,u.2.2.1+v.2.2.1,
  u.2.2.2.1+v.2.2.2.1,u.2.2.2.2+v.2.2.2.2)
def subs (u : Tag) : List Tag :=
  (List.range (u.1+1)).flatMap fun i =>
    (List.range (u.2.1+1)).flatMap fun j =>
      (List.range (u.2.2.1+1)).flatMap fun k =>
        (List.range (u.2.2.2.1+1)).flatMap fun l =>
          (List.range (u.2.2.2.2+1)).map fun m => (i,j,k,l,m)
def smaller (u : Tag) : Tag :=
  if u.1>0 then (u.1-1,u.2)
  else if u.2.1>0 then (0,u.2.1-1,u.2.2)
  else if u.2.2.1>0 then (0,0,u.2.2.1-1,u.2.2.2)
  else if u.2.2.2.1>0 then (0,0,0,u.2.2.2.1-1,u.2.2.2.2)
  else (0,0,0,0,u.2.2.2.2-1)
def cf (u v : Tag) : ℕ :=
  Nat.choose u.1 v.1 * Nat.choose u.2.1 v.2.1 * Nat.choose u.2.2.1 v.2.2.1 *
    Nat.choose u.2.2.2.1 v.2.2.2.1 * Nat.choose u.2.2.2.2 v.2.2.2.2
def findMark (ms : List Mark) (u : Tag) :=
  ((ms.find? fun m => m.1 == u).map Prod.snd).getD []
def dose (q : Tape) (t : ℕ) :=
  ev Z (q.zipIdx.map fun (x,j) =>
    x*(if t == 0 then (Nat.factorial j:ℤ) else (Nat.factorial (t+j-1):ℤ)))
def markTest (ms : List Mark) (q : Tape) (den base : ℕ) (m : Mark) : Bool :=
  let (u,row) := m
  let v := smaller u
  findMark ms u == row && row.length == 56 && decide (size row < 2^3000 ∧ wgt u ≤ 12) &&
    (subs u).all (fun k => (findMark ms k).length == 56) &&
    (if wgt u == 0 then
        row[0]! == (base:ℤ) &&
          let lhs := ev Z (row.zipIdx.map fun (x,j) => x*(j:ℤ))
          ((den:ℤ)*lhs-dose (0::q.tail) 0*ev Z row)%Z^56 == 0
     else
       let sum0 := ((subs v).map fun k =>
         (cf v k:ℤ)*dose q (wgt u-wgt k)*ev Z (findMark ms k)).sum
       ((den:ℤ)*ev Z row-sum0)%Z^56 == 0)
def active (p : ℚ) (a b : List ℚ) (q : Tape) (d : ℕ) : Bool :=
  a.length == 7 && b.length == 7 && a.head? == some 1 && b.head? == some 1 &&
  [a,b].all (fun xs => xs.zipIdx.all fun (u,i) => decide (|u| * Nat.factorial i ≤ 1)) &&
  q.length == 13 && decide (0 < d ∧ d < 2^202 ∧ size q < 2^205) &&
  rat q d == Integrals.mul p (Poisson.prod a b)
def rise (m n l : ℕ) := ((List.range l).map fun i => m+n*i).prod
def evalMoment (m n : ℕ) (u : Mark) : Tag × ℤ :=
  let h := wgt u.1
  (u.1, X^h * ev X (u.2.zipIdx.map fun (v,i) =>
    v*(n^(h+i)*(rise m n 67/rise m n (h+i)) : ℕ)))
def readMoment (ms : List (Tag × ℤ)) (u : Tag) :=
  ((ms.find? fun x => x.1 == u).map Prod.snd).getD 0
def covers (ms : List Mark) (L R : List Shape) :=
  L.all fun u => R.all fun v => (findMark ms (join u.1 v.1)).length == 56
def square (ms : List (Tag × ℤ)) (L : List Shape) (mass : Bool) :=
  (L.map fun (u,t,f) => (L.map fun (v,w,g) =>
    let n := 2*(t+w)
    let j := if mass then n+1 else n
    let l := if mass then 315/(n+1) else 225/((2*t+1)*(2*w+1))
    ev X f * ev X g * readMoment ms (join u v) * (1-X)^j * (l:ℕ)).sum).sum

def factorialValue (v : Tape) (n : ℕ) :=
  Z^n * ev Z (v.zipIdx.map fun (x,i) => x*(Nat.factorial (i+n):ℕ))
def slice (amp : Tape) (u : Tag) (w : ℕ) (g : Shape) (r : Tape) :=
  let (v,t,_) := g
  if cf v u == 0 then 0 else
    ((List.range (w+1)).map fun j =>
      let a := 2*(t+j)+1
      let b := wgt v-wgt u+2*(w-j)
      let z := cf v u*Nat.choose (2*w) (2*j)*(315/a)
      (z:ℤ)*Z*factorialValue r a*factorialValue amp b).sum
def sliceTest (amp : Tape) (rows : List Shape) (back : List Tape) (r : Shape) :=
  let (u,t,f) := r
  decide (t ≤ 2 ∧ f.length ≤ 41 ∧ size f < 2^500 ∧
    ev Z f = ((rows.zip back).map fun (x,v) => slice amp u t x v).sum)
def coversAll (rows is : List Shape) : Bool :=
  let keys := is.map fun (k,t,_) => (k,t)
  decide (keys.Pairwise (· ≠ ·)) &&
    rows.all (fun (k,_,_) => (subs k).all fun u => (List.range 3).all fun t =>
      keys.contains (u,t)) &&
    is.all (fun (k,_,_) => rows.any fun (i,_,_) => k == i)
def edge (ms : List (Tag × ℤ)) (rows inners : List Shape) :=
  (inners.map fun (u,w,g) =>
    let r := g.zipIdx.map fun (v,l) => (v:ℤ)*(Nat.factorial 40/Nat.factorial l:ℕ)
    let p := (rows.map fun (v,t,f) =>
      if w == t then ev X f*readMoment ms (join u v) else 0).sum
    p * ev (1-X) r).sum

def bindPoly (r : Tape) (d : ℕ) (v : ℤ) (b : ℕ) :=
  decide (0 < d ∧ d ≤ b ∧ b < 2^5580 ∧ b%d = 0 ∧
    size r < d*2^400 ∧ ev X r * (b/d:ℕ) = v)
def integrate (r : Tape) (d m n a b z : ℕ) (ans : ℚ) : Bool :=
  let ys := r.zipIdx.map fun (x,i) => (x*(a^i : ℕ),(m+n*i)*b^i)
  0 < d && 0 < z && 0 < b && ys.all (fun (_,v) => 0 < v && z%v == 0) &&
    decide ((n:ℚ) * ((ys.map fun (x,v) => x*(z/v:ℕ)).sum : ℤ) / (z*d:ℕ) = ans)
def coherent (L : List Shape) :=
  L.length ≤ 18 && L.all fun (k,t,v) =>
    decide (t ≤ 2 ∧ wgt k ≤ 6 ∧ v.length ≤ 23 ∧ wgt k+v.length ≤ 25 ∧ size v < 10^26)

theorem magnitude :
    (2:ℕ)^3000*(56*2^202+64*128*2^205*Nat.factorial 23) < 2^3584 ∧
    (18:ℕ)*3*128*315*2^120*Nat.factorial 31*Nat.factorial 16+2^500 < 2^3584 ∧
    (2:ℕ)^3000*2^1150*4*33*18*10^26*2^500*Nat.factorial 40*2^40 + 2^5980 < 2^6144 ∧
    (2:ℕ)^3000*2^1150*4*324*10^52*2^9*315*2^1000 + 2^5980 < 2^6144 := by
  decide +kernel

theorem tail :
    (11/112:ℚ)^56 < 1/(10:ℚ)^56 ∧
    (10:ℚ)^28*(1/10^56)*10^10 < 1/10^17 ∧
    (2:ℚ)*10^17/10^12=200000 := by decide +kernel

theorem splitCharge (L M t : ℝ) (h : 0 < M) :
    2*t*L-t^2*M ≤ L^2/M := by
  apply (le_div_iff₀ h).mpr
  nlinarith only [sq_nonneg (L-t*M)]

theorem linearLower (L M : ℝ) (h : M ≠ 0) :
    2*(L/M)*L-(L/M)^2*M = L^2/M := by field_simp; ring

theorem priceClip (q r d : ℝ) (hr : 0<r)
    (h : 1≤q*r) (hu : q*r≤1+d) : q/(1+d) ≤ 1/r ∧ 1/r ≤ q := by
  have hp : 0<1+d := by linarith
  exact ⟨(div_le_div_iff₀ hp hr).mpr (by linarith),
    (div_le_iff₀ hr).mpr h⟩

#print axioms magnitude
#print axioms tail
#print axioms splitCharge
#print axioms linearLower
#print axioms priceClip
end Poisson.EvenKernel
