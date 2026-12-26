import Poisson.Products
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace Poisson.Events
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
    (D : ℚ) (minGain maxFee : ℕ) : Bool :=
  let q := shape.map (·/100)
  let f := prod [1,-1] q
  let z := height (prod f f) 0
  let v := 24*height (prod f q) 0/z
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
  decide (coeffs.length = 148 ∧ coeffs[0]! = unit ∧ o.length = 208 ∧ 0 < d ∧
    (k = 2 → coeffs[139]! = 0 ∧ coeffs[135]! = 0 ∧ coeffs[133]! = 0) ∧ 0 < z ∧ z < 1 ∧ 0 < p ∧ p < 100000000 ∧ 0 < minGain ∧ (minGain:ℚ)*10^14 < gain)

def evenLabel (n : ℕ) : Bool := (n &&& 0x111111111111) == 0
def diagonal : List ℕ := [0, 1, 2, 4, 7, 3, 5, 8, 12, 11, 15, 20, 26, 33, 52, 6, 9, 13, 18, 17, 22, 29, 37, 45, 70, 24, 31, 40, 50, 61, 91, 66, 78, 114, 138, 10, 14, 19, 27, 25, 32, 41, 51, 62, 92, 35, 43, 55, 68, 80, 116, 86, 100, 143, 47, 58, 72, 88, 102, 145, 109, 125, 134, 16, 21, 28, 38, 36, 44, 56, 69, 81, 117, 48, 59, 73, 89, 103, 146, 110, 126, 64, 76, 94, 112, 128, 136, 83, 97, 119, 140, 23, 30, 39, 53, 49, 60, 74, 90, 104, 147, 65, 77, 95, 113, 129, 137, 84, 98, 120, 141, 106, 122, 34, 42, 54, 67, 79, 115, 85, 99, 142, 107, 123, 132, 131, 130, 46, 57, 71, 87, 101, 144, 108, 124, 133, 63, 75, 93, 111, 127, 135, 82, 96, 118, 139, 105, 121]
theorem evenCheck :
    (labels.filter evenLabel) = (diagonal.map fun i =>
      ((indices[i]!).map fun j => 2*16^j).sum) := by decide +kernel
#print axioms evenCheck
def badMean (z : ℚ) (cs : List ℕ) : ℚ :=
  let js := ((labels.zip (coeff cs)).filter fun u => evenLabel u.1).map Prod.snd
  ((diagonal.zip js).map fun (i,x) =>
    let low := indices[i]!
    (x:ℚ) * (if low == [11] then z else productMoment low false)).sum / (scale:ℚ)^2
def massTest (k : ℚ) (shape : Vec) (c : Row) (code : ℕ) (sq : List ℕ)
    (grams : List (List ℕ)) (D : ℚ) : Bool :=
  let f := prod [1,-1] (shape.map (·/100))
  let z := height (prod f f) 0
  let count := if k = 2 then 2 else 1
  let cost := ((grams.take count).map (badMean z)).sum/(count:ℚ)
  (List.range 148).map (word code) == c &&
    decide (sq.length = 99 ∧ (encode 0 code)^2 = packed sq ∧
      grams.length = 2*count ∧ cost = D)
def gramTest (sq : List ℕ) (d : ℤ) (grams : List (List ℕ)) (maxFee : ℕ) : Bool :=
  decide (bill sq d grams < (maxFee:ℚ)*10^14)
end Poisson.Events
