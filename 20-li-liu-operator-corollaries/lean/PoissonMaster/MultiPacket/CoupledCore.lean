import PoissonMaster.MultiPacket.Kernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace PoissonMaster.MultiPacket.Coupled

/-- All beta denominators for the trial divide D. -/
def a : ℕ := 961
def b : ℕ := 2500

def rising (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => rising i n * (a + b*(i+n))

def D : ℕ := rising 0 44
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
  | 0 => 36086244772635766325224806199571128274421733778503295492025847671400850151613753126795086142797943371055377461665532302724037958717985598969755052486895620894953771741454397681116422841215340631987634841
  | 1 => 21864068659420543416891974347495410112290209594149082280044361153648703420697013205741905685858896277512984852800990982659097408895799194190240907422186970833238071289258053249713394480825343442762500000
  | 2 => 16629625610743679762145654388940775946439745808943278998342574280342363563452647367175002883699730677082523814816470025768510210240503687829743168005277902885255413485614700024499439377953281250000000000
  | 4 => 26066342655761171861618611817084027935872387878144535894268887367379984218154979143885499958680976142050980541509341449526175930885571799313605209828731306627386428591053451084308308900039974452461452500
  | 5 => 18247950649700078370131174687326479629942212390686580226253209614710773634037310896732933906881327294425611403058940924699015198377610023597973132479809846064986817569830253072811663528074417531250000000
  | 8 => 20622408691231018406631178499017506252349842532337401150678882423672553793744535384519947798841380657450936723528933759261426175593065295973905869481475371792300724255279978011977041089023360518256250000
  | 9 => 15931278820892203575797133877430001574591440377788060681830750345355126541658219220520419966103796598520873562893042726261826762802197881923629206658325896629632670615163158895838007336242265625000000000
  | 12 => 17386191830107594511395118722294670673077537347723743045778865032782788858534614622140198244255012598460995159305530320566355948500019573279436594495341125483293959314798490138775665849736466578125000000
  | 16 => 15298990406188832669706126697751297345840715510326107352901165579453110355409231616009793353675016546989090046132899988914104940863605284765344758469922607830167648421777997334083163136773476562500000000
  | _ => 0

theorem tabulated : ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)] : List (ℕ × ℕ)).all (fun (j,k) => mom j k == original j k) = true := by decide +kernel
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

def charge (pen : List ℚ) (u v : Term) : ℤ :=
  let t := 2*(u.t+v.t)
  let z := (2*u.t+1)*(2*v.t+1)
  (mom (u.j+v.j) (u.k+v.k) * (fac/z) : ℕ) *
    (pen.zipIdx.map fun (q,l) => q.num * (be (weight u v + l) t : ℤ)).sum

def bil (f : Term → Term → ℤ) (ts : List Term) : ℤ :=
  (ts.map fun u => u.n.num * (ts.map fun v => v.n.num * f u v).sum).sum

def energy (us : List Term) : ℚ :=
  (bil (fun u v => mass u v) us : ℚ)/(D^2*fac : ℕ)
def score (us ts : List Term) (pen : List ℚ) : ℚ :=
  let e : ℚ := bil (fun u v => edge u v) us
  let k : ℚ := bil (fun u v => centre u v) us
  let l : ℚ := bil (charge pen) ts
  (1*k+2*(31/50)*e/D-l/2)/(D^2*fac : ℕ)
end PoissonMaster.MultiPacket.Coupled
