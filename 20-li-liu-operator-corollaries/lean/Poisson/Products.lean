import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Poisson.Events

abbrev Row := List ℤ
abbrev Vec := List ℚ
def unit : ℤ := 10^13

def coeff (w : ℕ) (cs : List ℕ) : Row :=
  cs.flatMap fun a => (List.range 30).map fun i =>
    ((((a >>> (w*i)) % 2^w : ℕ):ℤ) - 2^(w-1))

def pairUp (w : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | (i,x)::(j,y)::xs => (i,x+y*((1 <<< (w*(j-i)):ℕ):ℤ)) :: pairUp w xs
  | xs => xs

def combine (w : ℕ) (xs : List (ℕ × ℤ)) : ℕ → List (ℕ × ℤ)
  | 0 => xs
  | i+1 => pairUp w (combine w xs i)

def pack (w : ℕ) (ds : List ℕ) (us : Row) : ℤ :=
  ((combine w (ds.zip us) 13).head!).2

def packed (w : ℕ) (ds cs : List ℕ) : ℤ := pack w ds (coeff w cs)

def unroll (d : List ℕ) (n : ℕ) : List (ℕ × ℤ) :=
  d.zipIdx.map fun (pos,i) =>
    (pos, ((((n >>> (48*i)) % 2^48 : ℕ):ℤ) - 2^47))

def encode (d : List ℕ) (n : ℕ) : ℤ :=
  ((combine 144 (unroll d n) 9).head!).2

def checkTape (d ds t cs : List ℕ) : Bool :=
  decide (cs.length = (ds.length+29)/30 ∧ t.length = d.length ∧
    (t.map fun a => (encode d a)^2).sum = packed 144 ds cs)

def residual (L : ℤ) (labels : List ℕ) (a b u : Row) (d : ℤ) : ℕ :=
  ((labels.zip (a.zip (b.zip u))).map fun (n,x,y,z) =>
    ((y-x-(if n == 0 then unit*d else 0))*L^2+2*z).natAbs).sum

def unknown (L : ℤ) (labels : List ℕ) (large : ℕ → Bool) (a b u : Row) : ℕ :=
  ((labels.zip (a.zip (b.zip u))).map fun (n,x,y,z) =>
    if large n then ((x-y)*L^2+z).natAbs else 0).sum

def bill (L : ℤ) (labels : List ℕ) (large : ℕ → Bool)
    (cs : List ℕ) (d : ℤ) (ms : List (List ℕ)) : ℚ :=
  let u := coeff 256 cs
  let t := match ms.map (coeff 144) with
    | [a,b,c,e] => 2*(residual L labels a c u d + residual L labels b e u d)+unknown L labels large a b u
    | [a,c] => 2*residual L labels a c u d
    | _ => 0
  (t:ℚ)/(2*L^2)

theorem smallDigits :
    (300:ℕ)*(300*2^47)^2 < 2^142 ∧ 300^2*(2*16^14)^2 < (2:ℕ)^144 ∧
    (300:ℕ) < 2^9 ∧ (8192:ℕ) = 2^13 := by decide +kernel

/-- The lowest unequal signed digit cannot disappear in the higher powers. -/
theorem firstDigit (B x y u v : ℤ) (hB : 0 < B) (he : x+B*u=y+B*v)
    (hlo : -B < x-y) (hhi : x-y < B) : x=y := by
  rcases lt_trichotomy u v with h|h|h
  · nlinarith only [he, hhi, mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega) hB.le]
  · rw [h] at he
    exact add_right_cancel he
  · nlinarith only [he, hlo, mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega) hB.le]

#print axioms smallDigits
#print axioms firstDigit
end Poisson.Events
