import Poisson.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Even

/-- All beta denominators for the trial divide D. -/
def a : ℕ := 5041
def b : ℕ := 10000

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
  | 0 => 2672852787578373822908046403331560874948076347095025563785236631958449031958089353814969008166594087937063601251019531101430010514868127389601702619326277184154881
  | 1 => 1419308017361134187858537304760787149815251778835930569131692374726019254336372481204473494353692674782355594494609071746060952035135021282788774840523440200000000
  | 2 => 996767883432148803899106394805190604015490734270808765687275293379657635043402362766620240779698376637361902821993128897444036282349686940540796840000000000000000
  | 4 => 1777044603137008059908281632425743550926185989691526869081335437775712407391855165092061038605540913461248322086975288279655614995590803397115685539077373302410000
  | 5 => 1124461469301268408905896457177428177980917068487621851164322968709133573105663838863809065572497674751003625766599852844640648803331819171138128383522000000000000
  | 8 => 1317217156433685236045020473715738092679058687641159786348768638802474505882994243172571566825412021068451103300760090114944641724226148215716798955544720100000000
  | 9 => 942945102057471922111379648543390068051491576223135335001550629307789717577030068815752806821871480063555942991174924458440316351205712573053198420000000000000000
  | 12 => 1056496617728376823035302102510029033738981297867343832961984795632166711779518831167276726279573903103589252805573936064662203982041282843747263401761000000000000
  | 16 => 894733176539919291547764554546230652849499707520709457892523896467118644106781525307737579084873973359220281013395808000333697857074873506758499210000000000000000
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
def c : ℚ := 71/100
def p : ℚ := 5041/10000
def score (ts : List Term) : ℚ :=
  let e : ℚ := bil (fun u v => edge u v) ts
  let k : ℚ := bil (fun u v => centre u v) ts
  (k+2*c*e/D)/(D^2*fac : ℕ)
end Poisson.Even
