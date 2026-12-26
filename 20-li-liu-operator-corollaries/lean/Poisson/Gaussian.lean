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

def shape (D : Row) : Bool :=
  let K := 0::D
  let U := der K
  let W := der U
  let Z := (prod U U).zipWith (·-·) (prod K W)
  let r : ℚ := 1/3
  let V := K.zipIdx.map fun (v,i) => ev U r*v-ev K r*get U i
  decide (D.length = 4 ∧ get D 0 = 1 ∧ 0 < get D 1 ∧ 0 < get D 3 ∧
    (get D 2)^2 < 3*get D 1*get D 3) &&
    positive 0 r 6 true Z && positive r 1 4 false V

def doubles (D O : Row) (f : ℕ → ℕ → ℚ) : ℚ :=
  (D.zipIdx.map fun (v,i) =>
    (O.zipIdx.map fun (w,j) => v*w*f i j).sum).sum

def G (p : ℚ) (D : Row) : ℚ := doubles D D fun i j => beta p 0 (i+j+1)

def U (p c k : ℚ) (D : Row) : ℚ := doubles D D fun i j =>
  (k+2*c/(j+2:ℕ))*beta p 0 (i+j+2)

def cross (p a : ℚ) (D O : Row) : ℚ := doubles D O fun i j =>
  ((List.range (i+2)).map fun t =>
    (Nat.choose (i+1) t : ℚ) * (-a)^t * beta p t (j+1)).sum

/-- Integrated polynomial after s = z*t. -/
def integrated (p b : ℚ) (D : Row) : Row :=
  (List.range 8).map fun n => doubles D D fun i j =>
    let k := n-j
    if j ≤ n ∧ k ≤ i+1 then
      (Nat.choose (i+1) k : ℚ) * (-1)^k * (2*b)^(i+1-k) *
        ((List.range (k+1)).map fun t => (Nat.choose k t : ℚ)*beta p t (j+1)).sum
    else 0

def ratio (p : ℚ) (A : Row) : Bool :=
  positive 0 (3/8) 7 true (A.zipIdx.map fun (v,i) => v*(1+p+i)) &&
  positive 0 (1/3) 7 true (A.zipIdx.map fun (v,i) => v*(3/2^i-12/5))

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

def check (x c h : ℚ) (D O : Row) (root lo hi : ℚ) (cost gain : ℕ) : Bool :=
  let p := c*c
  let b := (2-h)/2
  let a := h-1
  let A := integrated p b D
  let fee := price p h b root A
  let g := G p D + hi*a*G p O
  let add := a*U p c 1 O + cross p a D O
  let u := U p c (if h = 1 then 2 else 1) D + lo*a*add
  let margin : ℚ := (2*x/(1+2*x)-1/10^10)*(u-(if h = 1 then fee else 51*fee/50))-g
  shape D &&
    (if h = 1 then ratio p A && decide (c = 1/2 ∧ upper b (p+1/2) root)
     else decide ((2*b/h)^2 ≤ 1/2 ∧ upper b p root)) &&
    (if O.isEmpty then decide (lo = 0 ∧ hi = 0)
     else decide (0 < add ∧ lower a p lo ∧ upper a p hi ∧ 0 ≤ G p O)) &&
    decide (0 < c ∧ c ≤ 4/5 ∧ h = max 1 (2-1/x) ∧ 1 ≤ h ∧ h < 4/3 ∧
      0 < fee ∧ (cost:ℚ) ≤ fee*10^12 ∧ fee*10^12 < (cost+1:ℚ) ∧
      0 < margin ∧ (gain:ℚ) ≤ margin*10^12 ∧ margin*10^12 < (gain+1:ℚ))

theorem mixed : check (41619/100000) (1/2) (1) [1, 727/100, -257/25, 571/100] []
    (297301778750680267/500000000000000000) (0) (0) 705737466380 75555996 = true := by decide +kernel

theorem even : check (6999/5000) (4/5) (8998/6999) [1, 19/25, -71/100, 21/50] []
    (10348765959749351/20000000000000000) (0) (0) 13087516854 13519741 = true := by decide +kernel

theorem dual : check (3293/2500) (3/4) (4086/3293) [1, 36/25, -243/100, 157/100] [53/100, 3/20, 3/100, 3/100]
    (579917926322584817/1000000000000000000) (224473885338083413/500000000000000000) (448947770676166827/1000000000000000000) 22967592435 89284011 = true := by decide +kernel

#print axioms rowBound
#print axioms mixed
#print axioms even
#print axioms dual
end Poisson.Gaussian
