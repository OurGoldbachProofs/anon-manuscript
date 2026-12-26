import Poisson.UHalfProductsMap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
noncomputable section
namespace Poisson.Events.UHalf

def ints (f : Vec) : ℚ :=
  (f.zipIdx.map fun (x,n) => if n%2 == 0 then 2*x/(n+1:ℕ) else 0).sum
def height (f : Vec) : ℕ → ℚ
  | 0 => ints (prod [23/576,1/576] f)
  | n+1 => height (prod [23/24,1/24] f) n
def mu (f : Vec) (j n : ℕ) : ℚ :=
  if j = 11 then height f n else (lowMu[j]!)[n]!
def power : List ℕ → ℕ → ℚ
  | [],_ => 1
  | j::js,n => ((List.range (n+1)).map fun i =>
    (-1)^i * (Nat.choose n i:ℚ)*power js (n-i)*(lowNu[j]!)[i]!).sum
def covar (a b : ℕ) : ℚ := 1/(2*a+2*b+1:ℕ)-(1:ℚ)/((2*a+1)*(2*b+1):ℕ)
def moved (f : Vec) (i j t z : ℕ) : ℚ :=
  let ev := fun (n m : ℕ) => ((List.range (n+1)).map fun e =>
    (-1)^e * (Nat.choose n e:ℚ)*power indices[i]! (n-e)*mu f j (m+e)).sum
  if z = 0 then
    ((List.range (t+1)).map fun e =>
      (Nat.choose (2*t) (2*e):ℚ)*ev (2*e) (2*t-2*e)/(2*e+1:ℕ)).sum -
      power indices[i]! (2*t) * mu f j 0 / (2*t+1:ℕ)
  else ((List.range t).map fun e =>
    (Nat.choose (2*t) (2*(e+1)):ℚ)*covar (e+1) z*ev (2*e+2*z+3) (2*t-2*e-2)).sum
def tilts (o : Row) (i : ℕ) :=
  ((flags.zip o).filter (fun ((j,_),_) => i==j)).map fun ((_,t),x) => (t,x)
def extraG (N : Vec) (o : Row) : ℚ :=
  ((flags.zip o).map fun ((i,t),a) =>
    ((tilts o i).map fun (z,b) =>
      N[i]! * ((a:ℤ):ℚ) * ((b:ℤ):ℚ) * covar t z*power indices[i]! (2*t+2*z+1)).sum).sum
def extraE (N f : Vec) (coeffs o : Row) : ℚ :=
  (edges.map fun (i,r,j,n) => N[r]!*n*
    ((tilts o r).map fun (t,v) =>
      (((0,coeffs[i]!)::tilts o i).map fun (z,w) => moved f r j t z * ((v:ℤ):ℚ) * ((w:ℤ):ℚ)).sum).sum).sum
def qform (N : Vec) (u : Row) : ℚ :=
  (List.zipWith (fun x y => x*((y:ℤ):ℚ)^2) N u).sum
def shapeTest (b k : ℚ) (p : ℕ) (shape : Vec) (coeffs o : Row) (d : ℤ)
    (D : ℚ) (minGain maxFee goal shortfall : ℕ) : Bool :=
  let q := shape.map (·/100)
  let f := prod [1,-1] q
  let z := height (prod f f) 0
  let v := (24/1)*height (prod f q) 0/z
  let N := norm z
  let lo := av v 0
  let hi := av v 1
  let G := qform (List.zipWith (·*·) N hi) coeffs + extraG N o
  let V := qform N coeffs
  let E := extraE N f coeffs o + (edges.map fun (i,r,j,n) =>
    let t : ℚ := N[r]! * (n:ℕ)*mu f j 0 * (coeffs[i]!:ℚ) * (coeffs[r]!:ℚ)
    min (t * lo[r]!) (t * hi[r]!)).sum
  let fee := (maxFee:ℚ)*10^14
  let gain : ℚ := b*(k*V+2*E-D-fee-(d:ℚ)*(unit:ℚ)*(p:ℚ)/100000000)-G
  let spread := qform (List.zipWith (·*·) N (List.zipWith (· - ·) hi lo)) coeffs +
    2*b*(edges.map fun (i,r,j,n) =>
      let t : ℚ := N[r]! * (n:ℕ)*mu f j 0 * (coeffs[i]!:ℚ) * (coeffs[r]!:ℚ)
      (max t (-t))*(hi[r]! - lo[r]!)).sum
  let gap := b*(d:ℚ)*(unit:ℚ)*((goal:ℚ)-(p:ℚ))/100000000-gain-b*fee-spread
  decide ((goal ≤ p ∨ (0 < shortfall ∧ (shortfall:ℚ)*10^14 < gap)) ∧
    coeffs.length = 223 ∧ coeffs[0]! = unit ∧ o.length = 215 ∧ 0 < d ∧
    (coeffs.all fun t => decide (t.natAbs < 2^47)) = true ∧ 0 < z ∧ z < 1 ∧ 0 < p ∧ p < 100000000 ∧ 0 < minGain ∧ (minGain:ℚ)*10^14 < gain)

def evenLabel (n : ℕ) : Bool := (n &&& 0x111111111111) == 0
theorem evenCheck :
    (labels.filter evenLabel) = (ordering.map fun i =>
      ((indices[i]!).map fun j => 2*16^j).sum) := by decide +kernel
#print axioms evenCheck
def badMean (z : ℚ) (cs : List ℕ) : ℚ :=
  let js := ((labels.zip (coeff 144 cs)).filter fun u => evenLabel u.1).map Prod.snd
  ((ordering.zip js).map fun (i,x) =>
    let low := indices[i]!
    (x:ℚ) * (if low == [11] then z else productMoment low false)).sum
def massTest (k : ℚ) (shape : Vec) (c : Row) (sq : List ℕ)
    (grams : List (List ℕ)) (D : ℚ) : Bool :=
  let f := prod [1,-1] (shape.map (·/100))
  let z := height (prod f f) 0
  let count := if k = 2 then 2 else 1
  let cost := ((grams.take count).map (badMean z)).sum/(count:ℚ)
  decide (sq.length = 187 ∧ (pack 256 shifts (ordinary c))^2 = packed 256 digits sq ∧
      grams.length = 2*count ∧ cost = D)
def gramTest (sq : List ℕ) (d : ℤ) (grams : List (List ℕ)) (maxFee : ℕ) : Bool :=
  decide (bill scale labels large sq d grams < (maxFee:ℚ)*10^14)

end Poisson.Events.UHalf
