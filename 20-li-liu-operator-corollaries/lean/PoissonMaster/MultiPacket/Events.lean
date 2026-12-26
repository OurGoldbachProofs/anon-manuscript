import PoissonMaster.MultiPacket.Products
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiPacket.Events
def norm (z : ℚ) : Vec := [1, 9/32, 5/8, 81/512, 63/128, 45/256, 81/128, 2187/16384, 567/4096, 99/128, 25/32, 405/4096, 729/4096, 315/1024, 19683/131072, 5103/65536, 891/4096, 225/1024, z, 3969/8192, 405/1024]
def av (v x : ℚ) : Vec := [1, (120582631+x)/10^8, (146743185+x)/10^8, (152316768+x)/10^8, (179462493+x)/10^8, (196973978+x)/10^8, (231370058+x)/10^8, (208708247+x)/10^8, (262485690+x)/10^8, (326359398+x)/10^8, (278115182+x)/10^8, (306933721+x)/10^8, (398848324+x)/10^8, (431538959+x)/10^8, (352695385+x)/10^8, (555479939+x)/10^8, (1048768682+x)/10^8, (619388521+x)/10^8, v, (1200671237+x)/10^8, (1208816637+x)/10^8]
def ints (f : Vec) : ℚ :=
  (f.zipIdx.map fun (x,n) => if n%2 == 0 then 2*x/(n+1:ℕ) else 0).sum
def height (f : Vec) : ℕ → ℚ
  | 0 => ints (prod [7/64,1/64] f)
  | n+1 => height (prod [7/8,1/8] f) n
def lows : Vec := [0,2/8,3/8,4/8,5/8]
def highs : Vec := [2/8,3/8,4/8,5/8,6/8]
def factors : Vec := [3,4,3,3,3]
def mu (f : Vec) (j n : ℕ) : ℚ :=
  if j = 5 then height f n else
  factors[j]! * (highs[j]!^(n+2)-lows[j]!^(n+2))/(n+2:ℕ)
def flags : List (ℕ × ℕ) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (10, 1), (12, 1), (13, 1), (16, 1), (19, 1), (20, 1), (0, 2), (0, 3)]
def indices : List (List ℕ) := [[], [0], [1], [0, 0], [2], [0, 1], [3], [0, 0, 0], [0, 2], [4], [1, 1], [0, 0, 1], [0, 3], [1, 2], [0, 0, 0, 0], [0, 0, 2], [0, 4], [0, 1, 1], [5], [2, 2], [1, 3]]
def edges : List (ℕ × ℕ × ℕ × ℕ) := [(1, 0, 0, 1), (2, 0, 1, 1), (3, 1, 0, 2), (4, 0, 2, 1), (5, 2, 0, 1), (5, 1, 1, 1), (6, 0, 3, 1), (7, 3, 0, 3), (8, 4, 0, 1), (8, 1, 2, 1), (9, 0, 4, 1), (10, 2, 1, 2), (11, 5, 0, 2), (11, 3, 1, 1), (12, 6, 0, 1), (12, 1, 3, 1), (13, 4, 1, 1), (13, 2, 2, 1), (14, 7, 0, 4), (15, 8, 0, 2), (15, 3, 2, 1), (16, 9, 0, 1), (16, 1, 4, 1), (17, 10, 0, 1), (17, 5, 1, 2), (18, 0, 5, 1), (19, 4, 2, 2), (20, 6, 1, 1), (20, 2, 3, 1)]
def power : List ℕ → ℕ → ℚ
  | [],_ => 1
  | j::js,n => ((List.range (n+1)).map fun i =>
    (-1)^i * (Nat.choose n i:ℚ)*power js (n-i)*mu [] j i/mu [] j 0).sum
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
def test (b k : ℚ) (p : ℕ) (shape : Vec) (coeffs o : Row) (d : ℤ) (ms : List MatrixRows) : Bool :=
  let q := shape.map (·/100)
  let f := prod [1,-1] q
  let z := height (prod f f) 0
  let v := 8*height (prod f q) 0/z
  let N := norm z
  let lo := av v 0
  let hi := av v 1
  let G := qform (List.zipWith (·*·) N hi) coeffs + extraG N o
  let V := qform N coeffs
  let E := extraE N f coeffs o + (edges.map fun (i,r,j,n) =>
    let t : ℚ := N[r]! * (n:ℕ)*mu f j 0 * (coeffs[i]!:ℚ) * (coeffs[r]!:ℚ)
    min (t * lo[r]!) (t * hi[r]!)).sum
  let bad := ms.take (if k = 2 then 2 else 1)
  let D := (bad.map fun m => (m.map (qform N)).sum).sum/(bad.length:ℚ)
  let fee := bill coeffs d ms
  let gain : ℚ := b*(k*V+2*E-D-fee-(d:ℚ)*(unit:ℚ)*(p:ℚ)/100000000)-G
  ms.all (fun g => g.length == 21 && g.all (fun u => u.length == 21)) &&
    decide (ms.length = (if k = 2 then 4 else 2) ∧ coeffs.length = 21 ∧ coeffs[0]! = unit ∧
      o.length = 17 ∧ 0 < d ∧ 0 < z ∧ z < 1 ∧ 0 < p ∧ p < 100000000 ∧
      fee < 10000000000000000 ∧
      10000000000000000000 < gain)
end PoissonMaster.MultiPacket.Events
