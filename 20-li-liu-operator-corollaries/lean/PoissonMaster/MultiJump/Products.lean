import PoissonMaster.MultiJump.ProductsMap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Events

def encode (w : ℤ) (a : ℕ) : ℤ :=
  let x0 := word a 0
  let x1 := word a 1
  let x2 := word a 2
  let x3 := word a 3
  let x4 := word a 4
  let x5 := word a 5
  let x6 := word a 6
  let x7 := word a 7
  let x8 := word a 8
  let x9 := word a 9
  let x10 := word a 10
  let x11 := word a 11
  let x12 := word a 12
  let x13 := word a 13
  let x14 := word a 14
  let x15 := word a 15
  let x16 := word a 16
  let x17 := word a 17
  let x18 := word a 18
  let x19 := word a 19
  let x20 := word a 20
  let x21 := word a 21
  let x22 := word a 22
  let x23 := word a 23
  let x24 := word a 24
  let x25 := word a 25
  let x26 := word a 26
  let x27 := word a 27
  let x28 := word a 28
  let x29 := word a 29
  let x30 := word a 30
  let x31 := word a 31
  let x32 := word a 32
  let x33 := word a 33
  let x34 := word a 34
  let x35 := word a 35
  let x36 := word a 36
  let x37 := word a 37
  let x38 := word a 38
  let x39 := word a 39
  let x40 := word a 40
  let x41 := word a 41
  let x42 := word a 42
  let x43 := word a 43
  let x44 := word a 44
  let x45 := word a 45
  let x46 := word a 46
  let x47 := word a 47
  let x48 := word a 48
  let x49 := word a 49
  let x50 := word a 50
  let x51 := word a 51
  let x52 := word a 52
  let x53 := word a 53
  let x54 := word a 54
  let x55 := word a 55
  let x56 := word a 56
  let x57 := word a 57
  let x58 := word a 58
  let x59 := word a 59
  let x60 := word a 60
  let x61 := word a 61
  let x62 := word a 62
  let x63 := word a 63
  let x64 := word a 64
  let y0 := x0
  let y1 := x1-2*w*(x16+x31)
  let y2 := x2-2*w*(x25+x45)
  let y3 := x3
  let y4 := x4-2*w*(x36+x60)
  let y5 := x5
  let y6 := x6
  let y7 := x7
  let y8 := x8
  let y9 := x9
  let y10 := x10
  let y11 := x11
  let y12 := x12
  let y13 := x13
  let y14 := x14
  let y15 := x15
  let y16 := (if w = 0 then x16 else x25+x36)
  let y17 := x17
  let y18 := x18
  let y19 := x19
  let y20 := x20
  let y21 := x21
  let y22 := x22
  let y23 := x23
  let y24 := x24
  let y25 := (if w = 0 then x25 else x16+x36)
  let y26 := x26
  let y27 := x27
  let y28 := x28
  let y29 := x29
  let y30 := x30
  let y31 := (if w = 0 then x31 else x45+x60)
  let y32 := x32
  let y33 := x33
  let y34 := x34
  let y35 := x35
  let y36 := (if w = 0 then x36 else x16+x25)
  let y37 := x37
  let y38 := x38
  let y39 := x39
  let y40 := x40
  let y41 := x41
  let y42 := x42
  let y43 := x43
  let y44 := x44
  let y45 := (if w = 0 then x45 else x31+x60)
  let y46 := x46
  let y47 := x47
  let y48 := x48
  let y49 := x49
  let y50 := x50
  let y51 := x51
  let y52 := x52
  let y53 := x53
  let y54 := x54
  let y55 := x55
  let y56 := x56
  let y57 := x57
  let y58 := x58
  let y59 := x59
  let y60 := (if w = 0 then x60 else x31+x45)
  let y61 := x61
  let y62 := x62
  let y63 := x63
  let y64 := x64
  let z0 := (1350000000)*y0+(-253290000)*y3+(-370800000)*y10+(142568498)*y14+(-293355000)*y19+(69570320)*y30+(-672440000)*y35+(55039917)*y52+(-462802500)*y59+(305539200)*y64
  let z1 := (1350000000)*y1+(-759870000)*y7+(-370800000)*y17+(712842490)*y27+(-293355000)*y32+(208710960)*y50+(-672440000)*y55
  let z2 := (1350000000)*y2+(-253290000)*y11+(-1112400000)*y26+(142568498)*y38+(-293355000)*y46
  let z3 := (1350000000)*y3+(-1519740000)*y14+(-370800000)*y30+(-293355000)*y52
  let z4 := (1350000000)*y4+(-253290000)*y15+(-370800000)*y37+(142568498)*y48+(-880065000)*y61
  let z5 := (1350000000)*y5+(-759870000)*y21+(-1112400000)*y43
  let z6 := (1350000000)*y6+(-253290000)*y22+(-370800000)*y47
  let z7 := (1350000000)*y7+(-2532900000)*y27+(-370800000)*y50
  let z8 := (1350000000)*y8+(-759870000)*y28+(-370800000)*y57
  let z9 := (1350000000)*y9+(-253290000)*y29+(-370800000)*y63
  let z10 := (1350000000)*y10+(-253290000)*y30+(-2224800000)*y64
  let z11 := (1350000000)*y11+(-1519740000)*y38
  let z12 := (1350000000)*y12+(-759870000)*y39
  let z13 := (1350000000)*y13+(-253290000)*y40
  let z14 := (1350000000)*y14
  let z15 := (1350000000)*y15+(-1519740000)*y48
  let z16 := (1350000000)*y16+(-759870000)*y49
  let z17 := (1350000000)*y17+(-759870000)*y50
  let z18 := (1350000000)*y18+(-253290000)*y51
  let z19 := (1350000000)*y19+(-253290000)*y52
  let z20 := (1350000000)*y20+(-253290000)*y53
  let z21 := (1350000000)*y21
  let z22 := (1350000000)*y22
  let z23 := (1350000000)*y23
  let z24 := (1350000000)*y24
  let z25 := (1350000000)*y25
  let z26 := (1350000000)*y26
  let z27 := (1350000000)*y27
  let z28 := (1350000000)*y28
  let z29 := (1350000000)*y29
  let z30 := (1350000000)*y30
  let z31 := (1350000000)*y31
  let z32 := (1350000000)*y32
  let z33 := (1350000000)*y33
  let z34 := (1350000000)*y34
  let z35 := (1350000000)*y35
  let z36 := (1350000000)*y36
  let z37 := (1350000000)*y37
  let z38 := (1350000000)*y38
  let z39 := (1350000000)*y39
  let z40 := (1350000000)*y40
  let z41 := (1350000000)*y41
  let z42 := (1350000000)*y42
  let z43 := (1350000000)*y43
  let z44 := (1350000000)*y44
  let z45 := (1350000000)*y45
  let z46 := (1350000000)*y46
  let z47 := (1350000000)*y47
  let z48 := (1350000000)*y48
  let z49 := (1350000000)*y49
  let z50 := (1350000000)*y50
  let z51 := (1350000000)*y51
  let z52 := (1350000000)*y52
  let z53 := (1350000000)*y53
  let z54 := (1350000000)*y54
  let z55 := (1350000000)*y55
  let z56 := (1350000000)*y56
  let z57 := (1350000000)*y57
  let z58 := (1350000000)*y58
  let z59 := (1350000000)*y59
  let z60 := (1350000000)*y60
  let z61 := (1350000000)*y61
  let z62 := (1350000000)*y62
  let z63 := (1350000000)*y63
  let z64 := (1350000000)*y64
  ((((((z0+z2*((1 <<< 192:ℕ):ℤ))+(z10+z26*((1 <<< 192:ℕ):ℤ))*((1 <<< 384:ℕ):ℤ))+((z64+z1*((1 <<< 960:ℕ):ℤ))+(z5+z17*((1 <<< 192:ℕ):ℤ))*((1 <<< 1152:ℕ):ℤ))*((1 <<< 768:ℕ):ℤ))+(((z43+z3*((1 <<< 1152:ℕ):ℤ))+(z11+z30*((1 <<< 192:ℕ):ℤ))*((1 <<< 1344:ℕ):ℤ))+((z7+z21*((1 <<< 192:ℕ):ℤ))+(z50+z14*((1 <<< 1344:ℕ):ℤ))*((1 <<< 384:ℕ):ℤ))*((1 <<< 2880:ℕ):ℤ))*((1 <<< 2304:ℕ):ℤ))+((((z38+z27*((1 <<< 1536:ℕ):ℤ))+(z6+z20*((1 <<< 192:ℕ):ℤ))*((1 <<< 8832:ℕ):ℤ))+((z47+z12*((1 <<< 1344:ℕ):ℤ))+(z33+z22*((1 <<< 1536:ℕ):ℤ))*((1 <<< 1536:ℕ):ℤ))*((1 <<< 9216:ℕ):ℤ))+(((z53+z39*((1 <<< 1536:ℕ):ℤ))+(z35+z55*((1 <<< 1728:ℕ):ℤ))*((1 <<< 12288:ℕ):ℤ))+((z4+z13*((1 <<< 192:ℕ):ℤ))+(z37+z8*((1 <<< 1344:ℕ):ℤ))*((1 <<< 384:ℕ):ℤ))*((1 <<< 23616:ℕ):ℤ))*((1 <<< 12480:ℕ):ℤ))*((1 <<< 7104:ℕ):ℤ))+(((((z23+z57*((1 <<< 192:ℕ):ℤ))+(z15+z40*((1 <<< 192:ℕ):ℤ))*((1 <<< 1536:ℕ):ℤ))+((z28+z48*((1 <<< 1728:ℕ):ℤ))+(z24+z62*((1 <<< 192:ℕ):ℤ))*((1 <<< 10752:ℕ):ℤ))*((1 <<< 3264:ℕ):ℤ))+(((z41+z19*((1 <<< 25536:ℕ):ℤ))+(z46+z32*((1 <<< 1536:ℕ):ℤ))*((1 <<< 25728:ℕ):ℤ))+((z52+z61*((1 <<< 39744:ℕ):ℤ))+(z9+z25*((1 <<< 192:ℕ):ℤ))*((1 <<< 62400:ℕ):ℤ))*((1 <<< 28992:ℕ):ℤ))*((1 <<< 15744:ℕ):ℤ))+((((z63+z16*((1 <<< 1344:ℕ):ℤ))+(z42+z29*((1 <<< 1536:ℕ):ℤ))*((1 <<< 1536:ℕ):ℤ))+((z49+z44*((1 <<< 10752:ℕ):ℤ))+(z36+z56*((1 <<< 1728:ℕ):ℤ))*((1 <<< 38016:ℕ):ℤ))*((1 <<< 4800:ℕ):ℤ))+(((z58+z59*((1 <<< 61824:ℕ):ℤ))+(z18+z45*((1 <<< 192:ℕ):ℤ))*((1 <<< 97152:ℕ):ℤ))+((z31+z51*((1 <<< 1728:ℕ):ℤ))+(z60+(z34+z54*((1 <<< 1728:ℕ):ℤ))*((1 <<< 18432:ℕ):ℤ))*((1 <<< 41472:ℕ):ℤ))*((1 <<< 98880:ℕ):ℤ))*((1 <<< 90048:ℕ):ℤ))*((1 <<< 107520:ℕ):ℤ))*((1 <<< 45120:ℕ):ℤ))
def radix : ℕ := 2^192
def step (x : ℕ) := x >>> 49152
def coarse (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => step (coarse x j)
def digit (n e : ℕ) : ℤ :=
  let d := ((coarse (n+n) (e/256) >>> (192*(e%256))) + 1) / 2 % radix
  if d < radix/2 then (d:ℤ) else (d:ℤ)-(radix:ℤ)
def coeff (w : ℤ) (m : List ℕ) : Row :=
  let n := (m.map fun r => (encode w r).natAbs^2).sum
  digits.map (digit n)
def exponent (n : ℕ) : ℕ := 9*(n/1%16)+1*(n/16%16)+225*(n/256%16)+83*(n/4096%16)+793*(n/65536%16)+1770*(n/1048576%16)+2091*(n/16777216%16)+1264*(n/268435456%16)
theorem noCollision :
    labels.length = 817 ∧ labels.map exponent = digits ∧
    indices.map (fun js => (js.map fun j => ([9,1,225,83,793,1770,2091,1264]:List ℕ)[j]!).sum) = shifts ∧
    (digits.zip digits.tail).all (fun (a,b) => decide (a < b)) = true := by decide +kernel
def residual (a b u : Row) (d : ℤ) : ℕ :=
  ((labels.zip (a.zip (b.zip u))).map fun (n,x,y,z) =>
    (y-x+2*z-(if n == 0 then scale^2*unit*d else 0)).natAbs).sum
def unknown (a b u : Row) : ℕ :=
  ((labels.zip (a.zip (b.zip u))).map fun (n,x,y,z) =>
    if large n then (x-y+z).natAbs else 0).sum
def bill (cs : ℕ) (d : ℤ) (ms : List (ℤ × List ℕ)) : ℚ :=
  let u := coeff 0 [cs]
  let t : ℕ := match ms.map (fun (w,m) => coeff w m) with
    | [a,b,c,e] => 2*(residual a c u d + residual b e u d)+unknown a b u
    | [a,c] => 2*residual a c u d
    | _ => 0
  (Nat.cast t : ℚ)/(2*(scale:ℚ)^2)

end PoissonMaster.MultiJump.Events
