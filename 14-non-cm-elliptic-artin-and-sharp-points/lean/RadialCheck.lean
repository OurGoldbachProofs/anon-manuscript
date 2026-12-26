import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 24000000

namespace RadialCheck
abbrev Pol := List Int

def addP : Pol → Pol → Pol
  | [], p => p
  | p, [] => p
  | a::u,b::v => (a+b)::addP u v

def scaleP (a : Int) (u : Pol) : Pol := u.map (a * ·)

def mulP : Pol → Pol → Pol
  | [], _ => []
  | a::u, v => addP (scaleP a v) (0 :: mulP u v)

def powerP (u : Pol) : Nat → Pol
  | 0 => [1]
  | k+1 => mulP u (powerP u k)

-- Coefficients of (c+dT)^deg p * p((a+bT)/(c+dT)).
def chart (u v : Pol) : Pol → Pol
  | [] => []
  | [a] => [a]
  | a::b::p => addP (scaleP a (powerP v (p.length+1))) (mulP u (chart u v (b::p)))

def green (u : Pol) : Bool := match u with
  | [] => false
  | a::p => decide (0 < a) && p.all (fun b => decide (0 ≤ b))

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fac k

-- 12! L_i^(2)(2x)
def basis (i : Nat) : Pol :=
  (List.range (i+1)).map fun j =>
    (-2 : Int)^j * Int.ofNat (fac 12 / fac j * (fac (i+2) / (fac (i-j)*fac (j+2))))

def series (e : Int) : Nat → Pol → Pol
  | _, [] => []
  | i, a::p => addP (scaleP (a * e^i) (basis i)) (series e (i+1) p)

def fractionSeq (a b : Pol) : Nat → Pol
  | 0 => a
  | 1 => b
  | i+2 => addP (mulP [Int.ofNat (2*(i+2)),1] (fractionSeq a b (i+1)))
      (scaleP (-Int.ofNat ((i+2)*(i+1))) (fractionSeq a b i))


def mass : Int := 10^26

def num := fractionSeq [0] [1] 8
def den := fractionSeq [1] [2,1] 8

def below : Pol := (List.range 33).map fun i => Int.ofNat (fac 32 / fac i)
def above : Pol := addP below (List.replicate 32 0 ++ [1])

def core (w : Pol) (dual : Bool) : Pol :=
  let n := if dual then num else [6,6,3,1]
  let d := if dual then den else [0,0,0,0,1]
  let r := if dual then series (-1) 0 w else scaleP (-1) (series 1 0 w)
  addP (scaleP (mass * Int.ofNat (fac 12)) n) (mulP d r)

-- m and 535 are expressed in hundredths.
def numerator (m : Int) := scaleP (535^4) (mulP (powerP [2*m,-100] 2) [3*m,-100])

def weighted (p : Pol) (dual : Bool) (m l h : Int) : Pol :=
  let d := if dual then den else [0,0,0,0,1]
  let a := numerator m
  let b := 200*m^6
  let low := scaleP (2*b*l) (mulP below a)
  let high := scaleP (-l) (mulP above (mulP a a))
  let cost := scaleP (-(b^2*h)) above
  let adj := addP high (0 :: addP low (0 :: cost))
  let k := Int.ofNat (fac 12)
  if l == 0 then addP (scaleP (Int.ofNat (fac 32)) p) (scaleP (-(k*h)) (mulP d above))
  else addP (0 :: 0 :: scaleP (Int.ofNat (fac 32) * b^2) p) (scaleP k (mulP d adj))

def cover (p : Pol) (a : Int) : Pol → Bool
  | [] => true
  | b :: u => decide (a < b) && green (chart [a,b] [10000,10000] p) && cover p b u

def oddGain (u : Pol) : Int :=
  match u with
  | a :: _ => a
  | [] => 0

def target (w : Pol) (l r h j : Int) : Bool :=
  let k := Int.ofNat (fac 12)
  let q := oddGain (series (-1) 0 w) - oddGain (series 1 0 w)
  decide (151507*6*10^44*4*k*mass <
    10000*314159265358^4*(3*k*mass + 4*q + 4*k*(2*(h+j)-72*(l+r))))

def w0 : Pol := [13933338488036850172690432, -3855549941514951236517888, -201028947648486662209536, 351723646069839562276864, 5718124095694595686400, -43421941266758431145984, 309468870546385272832, 9031731239860290191360, -183047920749369131008, -1760779760575249121280, 56733877547928977408, 448417907505591943168]
theorem value0 : target w0 0 0 507463445971270182633472 0 = true := by decide +kernel
def base0A : Pol := core w0 false
theorem cells0A0 : cover (weighted base0A false 0 0 507463445971270182633472) 0 [38900] = true := by decide +kernel
theorem cells0A1 : cover base0A 38900 [51675, 54868, 55666, 56465, 58062, 64450, 90000, 120000, 135000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end0A : green (chart [55,1] [1,0] base0A) = true := by decide +kernel
def base0B : Pol := core w0 true
theorem cells0B0 : cover base0B 0 [45000, 50625, 53437, 54140, 54843, 56250, 67500, 90000, 105000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end0B : green (chart [55,1] [1,0] base0B) = true := by decide +kernel

def w1 : Pol := [18928921907392700267626496, -3879965825463715639590912, -396758905423805775085568, 362989519716631634247680, 30984438282806391472128, -45147385586009212190720, -4413628913672614051840, 9522330062951121158144, 742424766655967002624, -1868037644953189351424, -145670378293153660928, 479407463324883091456]
theorem value1 : target w1 0 0 0 480536714908690743820288 = true := by decide +kernel
def base1A : Pol := core w1 false
theorem cells1A0 : cover base1A 0 [45000, 50625, 53437, 53788, 54140, 54843, 56250, 67500, 90000, 105000, 112500, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end1A : green (chart [55,1] [1,0] base1A) = true := by decide +kernel
def base1B : Pol := core w1 true
theorem cells1B0 : cover (weighted base1B true 0 0 480536714908690743820288) 0 [36100] = true := by decide +kernel
theorem cells1B1 : cover base1B 36100 [49575, 52943, 54627, 55469, 56312, 63050, 90000, 120000, 135000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end1B : green (chart [55,1] [1,0] base1B) = true := by decide +kernel

def w2 : Pol := [16049127960931174149259264, -3852698633168956413706240, -283184980898557781344256, 348992164701120994738176, 16646558295738776813568, -43140508746017784463360, -1761848936307886915584, 9025931541379737976832, 222254991305408643072, -1767201896146422726656, -32357232592816779264, 451940487154014879744]
theorem value2 : target w2 0 0 297633704664018959990784 201981677510198179135488 = true := by decide +kernel
def base2A : Pol := core w2 false
theorem cells2A0 : cover (weighted base2A false 389 0 297633704664018959990784) 38900 [40800] = true := by decide +kernel
theorem cells2A1A : cover (weighted base2A false 389 0 0) 40800 [50050, 54675] = true := by decide +kernel
theorem cells2A1B : cover (weighted base2A false 389 0 0) 54675 [55831, 56987] = true := by decide +kernel
theorem cells2A1C : cover (weighted base2A false 389 0 0) 56987 [59300, 77800] = true := by decide +kernel
theorem cells2A2 : cover base2A 77800 [90000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end2A : green (chart [55,1] [1,0] base2A) = true := by decide +kernel
def base2B : Pol := core w2 true
theorem cells2B0 : cover (weighted base2B true 361 0 201981677510198179135488) 36100 [39700] = true := by decide +kernel
theorem cells2B1A : cover (weighted base2B true 361 0 0) 39700 [47825, 51887] = true := by decide +kernel
theorem cells2B1B : cover (weighted base2B true 361 0 0) 51887 [53918, 54934] = true := by decide +kernel
theorem cells2B1C : cover (weighted base2B true 361 0 0) 54934 [55950, 72200] = true := by decide +kernel
theorem cells2B2 : cover base2B 72200 [90000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end2B : green (chart [55,1] [1,0] base2B) = true := by decide +kernel

def w3 : Pol := [15427410136974337431830528, -4247114010084027098202112, -412304151963639912333312, 324810456005575564066816, 26647313220215632822272, -37974960594536854716416, -2768801311042429779968, 7673988845637748129792, 313150293932435701760, -1481980992070814531584, -36282149652985774080, 376185106919824424960]
theorem value3 : target w3 0 33089588915601798070272 292334363160858530414592 0 = true := by decide +kernel
def base3A : Pol := core w3 false
theorem cells3A0 : cover (weighted base3A false 389 0 292334363160858530414592) 38900 [40800] = true := by decide +kernel
theorem cells3A1A : cover (weighted base3A false 389 0 0) 40800 [50050, 54675] = true := by decide +kernel
theorem cells3A1B : cover (weighted base3A false 389 0 0) 54675 [55831, 56987] = true := by decide +kernel
theorem cells3A1C : cover (weighted base3A false 389 0 0) 56987 [59300, 77800] = true := by decide +kernel
theorem cells3A2 : cover base3A 77800 [90000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end3A : green (chart [55,1] [1,0] base3A) = true := by decide +kernel
def base3B : Pol := core w3 true
theorem cells3B0 : cover (weighted base3B true 397 33089588915601798070272 0) 39700 [49625, 54587, 59550, 79400] = true := by decide +kernel
theorem cells3B1 : cover base3B 79400 [90000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end3B : green (chart [55,1] [1,0] base3B) = true := by decide +kernel

def w4 : Pol := [15227078090137036214239232, -4545940479614726166282240, 27301398869193980379136, 290752319967120295198720, -16003191359738222739456, -31413289792504781078528, 3089859558042517897216, 6009233162092298633216, -690741219089102143488, -1127081532900625743872, 176813947942018252800, 300172204566673489920]
theorem value4 : target w4 60194206617425422581760 0 0 166713544443485352886272 = true := by decide +kernel
def base4A : Pol := core w4 false
theorem cells4A0A : cover (weighted base4A false 408 60194206617425422581760 0) 40800 [51000, 53550] = true := by decide +kernel
theorem cells4A0B : cover (weighted base4A false 408 60194206617425422581760 0) 53550 [56100, 61200] = true := by decide +kernel
theorem cells4A0C : cover (weighted base4A false 408 60194206617425422581760 0) 61200 [71400, 81600] = true := by decide +kernel
theorem cells4A1 : cover base4A 81600 [90000, 120000, 135000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end4A : green (chart [55,1] [1,0] base4A) = true := by decide +kernel
def base4B : Pol := core w4 true
theorem cells4B0 : cover (weighted base4B true 361 0 166713544443485352886272) 36100 [39700] = true := by decide +kernel
theorem cells4B1A : cover (weighted base4B true 361 0 0) 39700 [47825, 51887] = true := by decide +kernel
theorem cells4B1B : cover (weighted base4B true 361 0 0) 51887 [53918, 54934] = true := by decide +kernel
theorem cells4B1C : cover (weighted base4B true 361 0 0) 54934 [55950, 72200] = true := by decide +kernel
theorem cells4B2 : cover base4B 72200 [90000, 105000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end4B : green (chart [55,1] [1,0] base4B) = true := by decide +kernel

def w5 : Pol := [15079123403719510304227328, -4841830630748568401477632, -115948809106614233595904, 273552350068194892840960, -3682847327999166513152, -27585434001129837953024, 1595955814005819572224, 4962793718206697570304, -480634736030853169152, -898174131077750325248, 140414505863299432448, 234022668190024695808]
theorem value5 : target w5 56493612379207173668864 28461689668198331318272 0 0 = true := by decide +kernel
def base5A : Pol := core w5 false
theorem cells5A0A : cover (weighted base5A false 408 56493612379207173668864 0) 40800 [51000, 53550] = true := by decide +kernel
theorem cells5A0B : cover (weighted base5A false 408 56493612379207173668864 0) 53550 [56100, 61200] = true := by decide +kernel
theorem cells5A0C : cover (weighted base5A false 408 56493612379207173668864 0) 61200 [71400, 76500] = true := by decide +kernel
theorem cells5A0D : cover (weighted base5A false 408 56493612379207173668864 0) 76500 [81600] = true := by decide +kernel
theorem cells5A1 : cover base5A 81600 [90000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end5A : green (chart [55,1] [1,0] base5A) = true := by decide +kernel
def base5B : Pol := core w5 true
theorem cells5B0 : cover (weighted base5B true 397 28461689668198331318272 0) 39700 [49625, 54587, 59550, 79400] = true := by decide +kernel
theorem cells5B1 : cover base5B 79400 [90000, 105000, 120000, 150000, 190000, 230000, 300000, 370000, 450000, 550000] = true := by decide +kernel
theorem end5B : green (chart [55,1] [1,0] base5B) = true := by decide +kernel

end RadialCheck

#print axioms RadialCheck.value0
#print axioms RadialCheck.cells0A0
#print axioms RadialCheck.cells0A1
#print axioms RadialCheck.end0A
#print axioms RadialCheck.cells0B0
#print axioms RadialCheck.end0B
#print axioms RadialCheck.value1
#print axioms RadialCheck.cells1A0
#print axioms RadialCheck.end1A
#print axioms RadialCheck.cells1B0
#print axioms RadialCheck.cells1B1
#print axioms RadialCheck.end1B
#print axioms RadialCheck.value2
#print axioms RadialCheck.cells2A0
#print axioms RadialCheck.cells2A1A
#print axioms RadialCheck.cells2A1B
#print axioms RadialCheck.cells2A1C
#print axioms RadialCheck.cells2A2
#print axioms RadialCheck.end2A
#print axioms RadialCheck.cells2B0
#print axioms RadialCheck.cells2B1A
#print axioms RadialCheck.cells2B1B
#print axioms RadialCheck.cells2B1C
#print axioms RadialCheck.cells2B2
#print axioms RadialCheck.end2B
#print axioms RadialCheck.value3
#print axioms RadialCheck.cells3A0
#print axioms RadialCheck.cells3A1A
#print axioms RadialCheck.cells3A1B
#print axioms RadialCheck.cells3A1C
#print axioms RadialCheck.cells3A2
#print axioms RadialCheck.end3A
#print axioms RadialCheck.cells3B0
#print axioms RadialCheck.cells3B1
#print axioms RadialCheck.end3B
#print axioms RadialCheck.value4
#print axioms RadialCheck.cells4A0A
#print axioms RadialCheck.cells4A0B
#print axioms RadialCheck.cells4A0C
#print axioms RadialCheck.cells4A1
#print axioms RadialCheck.end4A
#print axioms RadialCheck.cells4B0
#print axioms RadialCheck.cells4B1A
#print axioms RadialCheck.cells4B1B
#print axioms RadialCheck.cells4B1C
#print axioms RadialCheck.cells4B2
#print axioms RadialCheck.end4B
#print axioms RadialCheck.value5
#print axioms RadialCheck.cells5A0A
#print axioms RadialCheck.cells5A0B
#print axioms RadialCheck.cells5A0C
#print axioms RadialCheck.cells5A0D
#print axioms RadialCheck.cells5A1
#print axioms RadialCheck.end5A
#print axioms RadialCheck.cells5B0
#print axioms RadialCheck.cells5B1
#print axioms RadialCheck.end5B
