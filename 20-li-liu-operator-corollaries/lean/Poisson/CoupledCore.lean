import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Coupled

/-- All beta denominators for the trial divide D. -/
def a : ℕ := 25
def b : ℕ := 64

def rising (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => rising i n * (a + b*(i+n))

def D : ℕ := rising 0 32
def fac : ℕ := Nat.factorial 10
def be (i n : ℕ) : ℕ := D / rising i (n+1) * b^(n+1) * Nat.factorial n

/-- Joint power-sum moments multiplied by rising 1 (2*j+3*k-1). -/
def raw (j k : ℕ) : ℕ :=
  if j+k = 0 then 1 else
  ((List.range (j+1-(if j = 0 then 0 else 1))).map fun f =>
    ((List.range (k+1-(if j = 0 then 1 else 0))).map fun g =>
      if _h : f+g < j+k then
        let m := 2*(j-f)+3*(k-g)-1
        Nat.choose (j-1) f * Nat.choose (k-(if j = 0 then 1 else 0)) g *
        raw f g * (if f+g = 0 then 1 else a) * b^m * Nat.factorial m
      else 0).sum).sum
termination_by j+k

def original (j k : ℕ) : ℕ := raw j k * (D / rising 1 (2*j+3*k-1))

def mom (j k : ℕ) : ℕ :=
  match j*4+k with
  | 0 => 87609417278220654024844568542783694392521836192541062391890820147092638071147413885712890625
  | 1 => 52705907787558463521445744694314755413346470007292089528851406230813166709175267280000000000
  | 2 => 39919371802986563240221223176435614782443804735736095837636198304957832424372961280000000000
  | 4 => 63000030402315975927978116704923106080015702430591325764955196510268863332061061670625000000
  | 5 => 43867855618252244955317815483311124960856717218132871865921028732575066612395873280000000000
  | 8 => 49669853191500948341638962165840403142992410675074803265668721540098122543900194280000000000
  | 9 => 38217602868449656714323834434729562920658365891101995046197002353936930617229639680000000000
  | 12 => 41765338094285899717177548818380967510524156205932761178778497200305788103139002880000000000
  | 16 => 36677676827735656998308066696221002287962702958483853727656390538544084134496993280000000000
  | _ => 0

theorem tabulated : ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)] : List (ℕ × ℕ)).all (fun (j,k) => mom j k == original j k) = true := by decide +kernel
#print axioms tabulated
def edge (u v : Term) : ℕ :=
  ((List.range (u.j+1)).map fun f =>
    ((List.range (u.k+1)).map fun g =>
      ((List.range (v.t+1)).map fun e =>
        let m := 2*(u.j-f+v.t-e)+3*(u.k-g)
        let i := v.i+2*(f+v.j)+3*(g+v.k)
        let r := 2*(u.t+e)+1
        let z := 1+weight u v+2*(v.t-e)
        Nat.choose u.j f * Nat.choose u.k g * Nat.choose (2*v.t) (2*e) *
          mom (f+v.j) (g+v.k) * be i m * be z r * (fac/r)).sum).sum).sum

def mass (u v : Term) : ℕ :=
  let t := 2*(u.t+v.t)+1
  mom (u.j+v.j) (u.k+v.k) * be (weight u v) t * (fac/t)

def centre (u v : Term) : ℕ :=
  let t := 2*(u.t+v.t)+2
  mom (u.j+v.j) (u.k+v.k) * be (weight u v) t * (fac/((2*u.t+1)*(2*v.t+1)))

def bil (f : Term → Term → ℤ) (ts : List Term) : ℤ :=
  (ts.map fun u => u.n.num * (ts.map fun v => v.n.num * f u v).sum).sum

def energy (us : List Term) : ℚ :=
  (bil (fun u v => mass u v) us : ℚ)/(D^2*fac : ℕ)
def c : ℚ := 5/8
def p : ℚ := 25/64
def score (ts : List Term) : ℚ :=
  let e : ℚ := bil (fun u v => edge u v) ts
  let k : ℚ := bil (fun u v => centre u v) ts
  (k+2*c*e/D)/(D^2*fac : ℕ)
end Poisson.Coupled
