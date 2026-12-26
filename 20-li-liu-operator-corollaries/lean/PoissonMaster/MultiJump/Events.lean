import PoissonMaster.MultiJump.Products
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Events
def ints (f : Vec) : ℚ :=
  (f.zipIdx.map fun (x,n) => if n%2 == 0 then 2*x/(n+1:ℕ) else 0).sum
def height (f : Vec) : ℕ → ℚ
  | 0 => ints (prod [11/144,1/144] f)
  | n+1 => height (prod [11/12,1/12] f) n
def mu (f : Vec) (j n : ℕ) : ℚ :=
  if j = 7 then height f n else (lowMu[j]!)[n]!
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
def normSum (N : Vec) (ms : List MatrixRows) : ℚ :=
  let rows := (ms.flatten.map fun u => u.map (fun z => z*z))
  let sums := rows.foldl (List.zipWith (·+·)) (List.replicate 65 (0:ℤ))
  (List.zipWith (fun x y => x*((y:ℤ):ℚ)) N sums).sum
def unpack (ms : List (List ℕ)) : List (ℤ × List ℕ) :=
  match ms with
  | [a,b,c,d] => [(1,a),(-1,b),(1,c),(-1,d)]
  | [a,b] => [(0,a),(0,b)]
  | _ => []
def shapeTest (b k : ℚ) (p : ℕ) (shape : Vec) (coeffs o : Row) (d : ℤ)
    (D : ℚ) (minGain maxFee : ℕ) : Bool :=
  let q := shape.map (·/100)
  let f := prod [1,-1] q
  let z := height (prod f f) 0
  let v := 12*height (prod f q) 0/z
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
  decide (coeffs.length = 65 ∧ coeffs[0]! = unit ∧ o.length = 69 ∧ 0 < d ∧
    (k = 2 → coeffs[45]! = 0) ∧ 0 < z ∧ z < 1 ∧ 0 < p ∧ p < 100000000 ∧ 0 < minGain ∧ (minGain:ℚ)*10^14 < gain)

/-- A state is represented by two rows of width 65. The first contains
65 packed square factors. The first entry of the second selects a packet. -/
def grams (tapes : List (List ℕ)) : List MatrixRows :=
  (unpack tapes).map fun (w,t) => [t.map Int.ofNat, List.replicate 65 w]

def readGram : MatrixRows → ℤ × List ℕ
  | t :: (w :: _) :: _ => (w.sign, t.map Int.natAbs)
  | _ => (0,[])

def payment (N : Vec) (g : MatrixRows) :=
  let m := readGram g
  normSum N [m.2.map (packet m.1)]

def massTest (k : ℚ) (shape : Vec) (coeffs : Row) (code : ℕ) (tapes : List (List ℕ)) (D : ℚ) : Bool :=
  let gs := grams tapes
  let f := prod [1,-1] (shape.map (·/100))
  let N := norm (height (prod f f) 0)
  let bad := gs.take (if k = 2 then 2 else 1)
  let cost := (bad.map (payment N)).sum/(bad.length:ℚ)
  (List.range 65).map (word code) == coeffs && gs.map readGram == unpack tapes &&
    gs.all (fun g => g.all fun r => r.length == 65) &&
    decide (gs.length = (if k = 2 then 4 else 2) ∧ cost = D)

def gramTest (code : ℕ) (d : ℤ) (tapes : List (List ℕ)) (maxFee : ℕ) : Bool :=
  decide (bill code d (unpack tapes) < (maxFee:ℚ)*10^14)
end PoissonMaster.MultiJump.Events
