import PoissonMaster.SignQuartic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace PoissonMaster.SOS.Joint

/-- Combine a cap on each of the four states with the good-set probability. -/
theorem proportion (b G E V k d p q D err gain : ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (bound : gain ≤ D+d*q+err)
    (bad : b*(k*V+2*E-gain) ≤ G)
    (gap : G < b*(k*V+2*E-D-d*p-err)) : p < q := by
  by_contra! h
  have h' : k*V+2*E-D-d*p-err ≤ k*V+2*E-gain := by
    linarith only [bound,mul_le_mul_of_nonneg_left h hd]
  exact gap.not_ge ((mul_le_mul_of_nonneg_left h' hb.le).trans bad)

/-- The two events in a branch are disjoint. A residual coefficient
    can always be paid for by a positive diagonal. -/
theorem repair (x y z : ℝ) :
    z*x*y ≤ |z| * ((x^2+y^2)/2) := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg h (sq_nonneg (x-y))]
  · rw [abs_of_nonpos h]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x+y))]

theorem wick (x y z a b c d e f g h i j : ℝ) :
    4*(a+b*x+c*(x^2-1/2)+d*y+e*(x^3-3*x/2)+f*x*y+
    g*(x^4-3*x^2+3/4)+h*(x^2-1/2)*y+i*z+j*(y^2-3/2)) =
    (4*a-2*c+3*g-6*j)+(4*b-6*e)*x+(4*c-12*g)*x^2+(4*d-2*h)*y+
    4*e*x^3+4*f*x*y+4*g*x^4+4*h*x^2*y+4*i*z+4*j*y^2 := by ring


abbrev Row := List ℤ
abbrev Gram := List Row
def unit : ℤ := 10^11
def keys : List ℕ := [0,1,2,10,3,11,4,12,100,20]
def raw : Row → Row
  | [a,b,c,d,e,f,g,h,i,j] => [4*a-2*c+3*g-6*j,4*b-6*e,4*c-12*g,4*d-2*h,
     4*e,4*f,4*g,4*h,4*i,4*j]
  | _ => []
def totals := ((keys.flatMap fun i => keys.map (i+·))).eraseDups
def high (n : ℕ) := decide (4 < n%10+2*(n/10%10)+4*(n/100))
def squares (r : Row) : Row :=
  let pairs := keys.zip (raw r)
  let terms := pairs.flatMap fun (i,a) => pairs.map fun (j,b) => (i+j,a*b)
  totals.map fun n => (terms.map fun (m,c) => if m == n then c else 0).sum
def coefficients (g : Gram) : Row :=
  (g.map squares).foldl (List.zipWith (·+·)) (totals.map fun _ => 0)
def residual (a b u : Row) (d : ℤ) : ℕ :=
  ((totals.zip (a.zip (b.zip u))).map fun (n,m,l,v) =>
    (l-m+2*v-(if n == 0 then 16*unit*d else 0)).natAbs).sum
def unknown (a b u : Row) : ℕ :=
  ((totals.zip (a.zip (b.zip u))).map fun (n,m,l,v) =>
    if high n then (m-l+v).natAbs else 0).sum
def fee (u : Row) (d : ℤ) (gs : List Gram) : ℚ :=
  let f := squares u
  let r : ℕ := match gs.map coefficients with
    | [a,b,c,e] => 2*(residual a c f d+residual b e f d)+unknown a b f
    | [a,c] => 2*residual a c f d
    | _ => 0
  7*(r:ℚ)/(32*unit^2)

def norm (z : ℚ) : List ℚ :=
  [1,1/2,1/2,3/2,3/4,3/4,3/2,3/4,z,9/2]
def qform (m : List ℚ) (u : Row) : ℚ :=
  ((m.zip u).map fun (x,y) => x*y^2).sum / (unit:ℚ)^2
def integ (f : List ℚ) : ℚ :=
  (f.zipIdx.map fun (x,n) => if n%2 == 0 then 2*x/(n+1:ℕ) else 0).sum

def av (z : ℚ) (x : ℚ) : List ℚ :=
  let v := PoissonMaster.SOS.Quartic.lows.map fun m => (m+x)/10^6
  [1,v[0]!,v[2]!,v[1]!,v[5]!,v[3]!,v[7]!,v[6]!,z,v[4]!]

/-- (child, parent, multiplicity times first moment). -/
def links (μ : ℚ) : List (ℕ × ℕ × ℚ) :=
  [(1,0,1/8),(2,1,2/8),(3,0,3/8),(4,2,3/8),(5,3,1/8),(5,1,3/8),
   (6,4,4/8),(7,5,2/8),(7,2,3/8),(8,0,μ),(9,3,6/8)]

def accounts (b k : ℚ) (p : ℕ) (shape : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram) : ℚ × ℚ :=
  let q := shape.map (·/100)
  let f := prod [1,-1] q
  let w : List ℚ := [3/16,1/16]
  let μ := integ (prod w f)
  let z := integ (prod w (prod f f))
  let hi := 4*integ (prod w (prod f q))/z
  let lo := av hi 0
  let up := av hi 1
  let m := norm z
  let V := qform m u
  let G := qform (List.zipWith (·*·) m up) u + 4/45*((o:ℚ)/unit)^2
  let slope := integ (prod w (prod f [1/4,1/3,1/12]))
  let E := ((links μ).map fun (i,j,t) =>
    let v := t*m[j]!*u[i]!*u[j]!
    min (v*lo[j]!) (v*up[j]!)).sum
  let L := (E + o*(-5/576*(u[1]!:ℚ)-11/576*(u[3]!:ℚ)+slope*u[8]!))/(unit:ℚ)^2
  let bad := gs.take (if k == 2 then 2 else 1)
  let mean := (bad.map fun g => (g.map (qform m)).sum).sum/(bad.length:ℚ)
  let cost := mean+(d:ℚ)/unit*p/10^7+fee u d gs
  (z,b*(k*V+2*L-cost)-G)

def test (b k : ℚ) (p : ℕ) (shape : List ℚ) (u : Row) (o d : ℤ) (gs : List Gram) : Bool :=
  let t := accounts b k p shape u o d gs
  gs.all (fun g => g.length == 10 && g.all (fun a => a.length == 10)) &&
    decide (gs.length = (if k = 2 then 4 else 2) ∧ u.length = 10 ∧ u[0]! = unit ∧
      0 < d ∧ 0 < t.1 ∧ t.1 < 1 ∧ 0 < p ∧ p < 10^7 ∧
      0 < t.2)
end PoissonMaster.SOS.Joint
