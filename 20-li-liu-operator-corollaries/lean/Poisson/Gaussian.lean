import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.Gaussian

theorem rowBound (a b c : ℝ) (h : c^2 ≤ a*b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*c ≤ a+b := by
  by_contra! H
  nlinarith only [h, sq_nonneg (a-b), mul_pos (sub_pos.mpr H)
    (show 0 < 2*c+(a+b) by linarith)]

abbrev Row := List ℚ
def get (z : Row) (k : ℕ) : ℚ := z[k]?.getD 0
def der (z : Row) : Row := z.tail.zipIdx.map fun (y,j) => y*(j+1 : ℕ)
def ev (z : Row) (x : ℚ) : ℚ := z.foldr (fun v a => v+x*a) 0

/-- Evaluate signs in homogeneous coordinates on [a,b]. -/
def positive (a b : ℚ) (n : ℕ) (strict : Bool) (z : Row) : Bool :=
  decide (z.length = n+1) && (List.range (n+1)).all fun i =>
    let t := (z.zipIdx.map fun (c,j) =>
      c*((List.range (j+1)).map fun k =>
        if k ≤ i then (Nat.choose j k : ℚ) * (Nat.choose (n-j) (i-k) : ℚ) *
          a^(j-k)*b^k else 0).sum).sum
    if strict then decide (0 < t) else decide (0 ≤ t)

def doubles (D O : Row) (f : ℕ → ℕ → ℚ) : ℚ :=
  (D.zipIdx.map fun (v,i) =>
    (O.zipIdx.map fun (w,j) => v*w*f i j).sum).sum

def shift (x : ℚ) (z : Row) : Row := (x+get z 0) :: z.tail

def positiveGrid (a : ℚ) (z : Row) : Bool :=
  (List.range 8).all fun i =>
    let y := a+(1-a)*(i:ℚ)/8
    positive y (y+(1-a)/8) 3 true z

def shape (D : Row) (q h : ℚ) : Bool :=
  let U := der D ++ [0]
  let R := D.zipWith (·-·) [q,-2*q,q,0]
  let L := R.zipWith (·+·) (0 :: U)
  decide (D.length = 4 ∧ 0 < q ∧ get D 0 = 1) &&
    positiveGrid 0 L &&
    if h = 1 then
      decide (q < 17/20) && positiveGrid 0 (shift (-4/25) R) &&
      positiveGrid 0 (shift (21/100) U) &&
      positiveGrid 0 (shift (2/5) (U.map (fun x => -x))) && positiveGrid (1/3) (shift (-1/2) R)
    else
      decide (37/30 ≤ h ∧ q ≤ 7/10) && positiveGrid 0 (shift (-318/1000) R) &&
      positiveGrid 0 (shift (423/1000) U) && positiveGrid 0 (U.map (fun x => -x))

def mu (p : ℚ) (i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then 1/(1+p) else (6+p)/((1+p)*(2+p)*(3+p))

structure Mon where
  i : ℕ
  j : ℕ
  c : ℚ

def mons (D : Row) (q : ℚ) : List Mon :=
  (D.zipIdx.map fun (v,i) => Mon.mk i 0 v) ++ [⟨0,1,-q⟩]

def mark (p : ℚ) (j k : ℕ) := mu p j * beta p (2*j) k

def G (p : ℚ) (D : Row) (q : ℚ) (H : Row) : ℚ :=
  let L := mons D q
  (L.map fun u => (L.map fun v =>
    u.c*v.c*mark p (u.j+v.j) (u.i+v.i+1)).sum).sum +
    4/45*doubles H H fun i j => beta p 0 (i+j+5)

def shapeShift (i : ℕ) : ℚ :=
  2/(3*(i+2:ℕ))-2/(i+3:ℕ)+4/(3*(i+4:ℕ))

def U (p c k : ℚ) (D : Row) (q : ℚ) (H : Row) : ℚ :=
  let L := mons D q
  let base := (L.map fun u =>
    let main := (L.map fun v =>
      u.c*v.c*(k+2*c/(u.i+2:ℕ))*mark p (u.j+v.j) (u.i+v.i+2)).sum
    let xy := (H.zipIdx.map fun (v,j) =>
      2*c*u.c*v*shapeShift u.i*mark p u.j (u.i+j+4)).sum
    main+xy-c*q/6*u.c*mark p u.j (u.i+4)).sum
  base - c*q/45*(H.zipIdx.map fun (v,i) => v*beta p 0 (i+6)).sum +
    8*c/45*doubles H H fun i j => beta p 0 (i+j+6)/(i+6:ℕ)

def cross (p a : ℚ) (D : Row) (q : ℚ) (O : Row) : ℚ :=
  ((mons D q).map fun u => (O.zipIdx.map fun (v,j) =>
    u.c*v*a^(2*u.j)*((List.range (u.i+2)).map fun t =>
      (Nat.choose (u.i+1) t : ℚ)*(-a)^t*mu p u.j*beta p (t+2*u.j) (j+1)).sum).sum).sum

/-- Basis z^i t^j (1-t)^k J^l for a parent of mass zt. -/
structure Power where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  c : ℚ

def large (D : Row) (q : ℚ) : List Power :=
  (D.zipIdx.map fun (v,i) => Power.mk i 0 i 0 v) ++
  [⟨0,0,0,1,-q⟩,⟨0,0,0,0,-q⟩,⟨1,0,0,0,2*q⟩,⟨2,0,0,0,-q⟩]

def small (D : Row) (q b a : ℚ) : List Power :=
  let L := D.zipIdx.flatMap fun (v,i) =>
    (List.range (i+2)).flatMap fun k =>
      (List.range (k+1)).map fun j =>
        Power.mk k j 0 0 (v*(Nat.choose (i+1) k : ℚ)*(-1)^k*(2*b)^(i+1-k)*Nat.choose k j)
  let correction : List Power :=
    [⟨0,0,0,1,-q⟩,⟨0,0,0,0,-q*a^2⟩,⟨1,0,0,0,-2*q*a⟩,⟨2,0,0,0,-q⟩]
  L ++ correction.flatMap fun v =>
    [⟨v.i,0,0,v.l,2*b*v.c⟩,⟨v.i+1,0,0,v.l,-v.c⟩,⟨v.i+1,1,0,v.l,-v.c⟩]

def integrated (p b a : ℚ) (D : Row) (q : ℚ) : Row :=
  let A := large D q
  let B := small D q b a
  (List.range 8).map fun n => (A.map fun u => (B.map fun v =>
    let l := u.l+v.l
    if u.i+v.i+2*l = n then u.c*v.c*mu p l*beta p (u.j+v.j+2*l) (u.k+v.k+1)
    else 0).sum).sum

def ratio (p : ℚ) (A : Row) : Bool :=
  positive 0 (3/8) 7 true (A.zipIdx.map fun (v,i) => v*(1+p+i)) &&
  positive 0 (1/3) 7 true (A.zipIdx.map fun (v,i) => v*(4/2^i-12/5)) &&
  positive 0 (1/3) 7 true (A.zipIdx.map fun (v,i) => v*(6/3^i-4))

def maximum (p b root fee : ℚ) (A : Row) : Bool :=
  let Z := prod [0,-p*root*(1-p),-p^2*root/b] A
  positive 0 (1/3) 9 true (shift (33*fee/10) Z)

def series (last i : ℕ) : ℚ :=
  if last = i then 2 else (Nat.choose (2*i) i : ℚ)/4^i

def price (p h b root : ℚ) (A : Row) : ℚ :=
  if h = 1 then p*b*root*((List.range 23).map fun m =>
    series 22 m * (A.zipIdx.map fun (v,i) => v*b^(i+m)/(p+3/2+(i+m:ℕ))).sum).sum
  else 2*p*b^2*root/h*((List.range 15).map fun m =>
    series 14 m * (2*b/h)^(2*m) * (A.zipIdx.map fun (v,i) =>
      v*b^i*beta p (2+i) (2*m)).sum).sum

def lower (x t a : ℚ) : Prop := 0 ≤ a ∧ a^t.den ≤ x^t.num.natAbs
def upper (x t a : ℚ) : Prop := 0 < a ∧ x^t.num.natAbs < a^t.den
instance (x t a : ℚ) : Decidable (lower x t a) := by unfold lower; infer_instance
instance (x t a : ℚ) : Decidable (upper x t a) := by unfold upper; infer_instance

def check (x c h : ℚ) (D : Row) (q : ℚ) (H O : Row)
    (δ root lo hi : ℚ) (cost gain : ℕ) : Bool :=
  let p := c*c
  let b := (2-h)/2
  let a := h-1
  let A := integrated p b a D q
  let fee := price p h b root A
  let g := G p D q H + hi*a*G p O 0 []
  let add := a*U p c 1 O 0 [] + cross p a D q O
  let u := U p c (if h = 1 then 2 else 1) D q H + lo*a*add
  let pay := fee*(1+(3*c*(16/25))^2/2*(33/10)*δ)
  let margin : ℚ := (2*x/(1+2*x)-1/10^10)*(u-pay)-g
  shape D q h &&
    (if h = 1 then ratio p A && decide (c = 19/40 ∧ δ = 0 ∧ upper b (p+1/2) root)
     else maximum p b root fee A && decide ((2*b/h)^2 ≤ 1/2 ∧ upper b p root)) &&
    (if O.isEmpty then decide (lo = 0 ∧ hi = 0)
     else decide (0 < add ∧ lower a p lo ∧ upper a p hi ∧ 0 ≤ G p O 0 [])) &&
    decide (0 < c ∧ c ≤ 3/4 ∧ 0 ≤ δ ∧ h = max 1 (2-1/x) ∧ 1 ≤ h ∧ h < 4/3 ∧
      0 < fee ∧ (cost:ℚ) ≤ fee*10^12 ∧ fee*10^12 < (cost+1:ℚ) ∧
      0 < margin ∧ (gain:ℚ) ≤ margin*10^12 ∧ margin*10^12 < (gain+1:ℚ))

theorem mixed : check (52007/125000) (19/40) (1) [1, 3453/10000, -11121/10000, 7581/10000] (8341/10000) [-7/250, 63/2500, -173/10000] []
    (0) (604735006376127703/1000000000000000000) (0) (0) 57716544050 1070956 = true := by decide +kernel

theorem even : check (139823/100000) (3/4) (179646/139823) [1, -3981/10000, 867/2500, -851/5000] (2961/5000) [81/10000, -561/10000, 183/10000] []
    (7/2500) (560767268038463093/1000000000000000000) (0) (0) 4788804057 220043 = true := by decide +kernel

theorem evenbroad : check (139917/100000) (3/4) (179834/139917) [1, -3981/10000, 867/2500, -851/5000] (2961/5000) [81/10000, -561/10000, 183/10000] []
    (7/500) (8758676897947313/15625000000000000) (0) (0) 4773563801 400853 = true := by decide +kernel

theorem evennormal : check (699/500) (3/4) (898/699) [1, -3981/10000, 867/2500, -851/5000] (2961/5000) [81/10000, -561/10000, 183/10000] []
    (0) (560819161210522541/1000000000000000000) (0) (0) 4792542411 994143 = true := by decide +kernel

theorem dual : check (263079/200000) (17/25) (326158/263079) [1, -377/1000, -831/5000, 2121/10000] (681/1000) [1/80, -63/2000, -1/500] [529/2000, 93/2000, 1/500, 1/625]
    (7/2500) (639369844636102883/1000000000000000000) (103335340856774257/200000000000000000) (258338352141935643/500000000000000000) 6282393649 381436 = true := by decide +kernel

theorem dualbroad : check (131607/100000) (17/25) (163214/131607) [1, -377/1000, -831/5000, 2121/10000] (681/1000) [1/80, -63/2000, -1/500] [529/2000, 93/2000, 1/500, 1/625]
    (7/500) (639218190365813873/1000000000000000000) (20682601944382703/40000000000000000) (64633131076195947/125000000000000000) 6267216966 1541743 = true := by decide +kernel

theorem dualnormal : check (131523/100000) (17/25) (163046/131523) [1, -377/1000, -831/5000, 2121/10000] (681/1000) [1/80, -63/2000, -1/500] [529/2000, 93/2000, 1/500, 1/625]
    (0) (127881386598163901/200000000000000000) (516581663374894967/1000000000000000000) (64572707921861871/125000000000000000) 6286110587 983127 = true := by decide +kernel

#print axioms rowBound
#print axioms mixed
#print axioms even
#print axioms evenbroad
#print axioms evennormal
#print axioms dual
#print axioms dualbroad
#print axioms dualnormal
end Poisson.Gaussian
