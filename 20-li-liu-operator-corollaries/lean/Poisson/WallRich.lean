import Poisson.Gaussian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 60000
namespace Poisson.WallRich

/-- Falling factorial for the homogeneous coefficients. -/
def fall (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (n-m)*fall n m

/-- Factorial-scaled coefficient in the simplex variables. -/
def entry (n a b i j k : ℕ) : ℤ :=
  fall a i * fall b j * fall (n-a-b) k * fall (n-i-j-k) (n-i-j-k)

abbrev Row := List ℤ

def part (n a b : ℕ) (row : Row) (j k : ℕ) : ℤ × ℤ :=
  row.zipIdx.foldl (fun w u =>
    let c := entry n a b u.2 j k
    let d := (u.2+1:ℕ)*c - j * entry n a b (u.2+1) (j-1) k
    (w.1+u.1*c,w.2+u.1*d)) (0,0)

/-- Degree five in the relative size-biased jump. -/
def test (n a b : ℕ) (data : List Row) (bound : ℕ) : Bool :=
  let x := data[0]?.getD []
  let y := data[1]?.getD []
  let z := data[2]?.getD []
  let v := data[3]?.getD []
  let base := [part n a b x 0 0, part n a b y 2 0, part n a b z 3 0, part n a b v 4 0]
  let l := part n a b y 0 2
  let m := part n a b z 0 3
  let o := part n a b v 0 4
  let scale : ℤ := 60 * fall n n
  (List.range 6).all fun t =>
    let eval := fun f : ℤ × ℤ → ℤ =>
      60*(base.map f).sum + 12*t*f l + 3*(fall t 2)*f m + (fall t 3)*f o
    decide ((bound:ℤ)*scale ≤ eval Prod.fst ∧ eval Prod.fst ≤ ((10^8:ℤ)-bound)*scale ∧
      (bound:ℤ)*scale ≤ eval Prod.snd)

def shape (rows : List Row) (n bound : ℕ) : Bool :=
  decide (0 < bound ∧ rows.length = 8 ∧ 4 ≤ n ∧ (rows[0]?.getD []).length ≤ n+1 ∧
    (rows[1]?.getD []).length ≤ n-1 ∧ (rows[2]?.getD []).length ≤ n-2 ∧
    (rows[3]?.getD []).length ≤ n-3 ∧ ((rows.drop 4).flatten.map Int.natAbs).sum < 50*10^7) &&
  (List.range (n+1)).all fun a => (List.range (n+1-a)).all fun b =>
    test n a b rows bound

def check (x c e h lo hi root : ℚ) (rows : List Row) (en vals : List ℕ)
    (n least cost gain : ℕ) : Bool :=
  let p := c*c
  let a := h-1
  let b := (2-h)/2
  let m := if h = 1 then 24 else 16
  let term := fun i => Gaussian.series m i
  let fee := (if h = 1 then b else 2*b*b/h) * root *
    (vals.zipIdx.map (fun u => (u.1 : ℚ) * term u.2)).sum / 10^18
  let energy := fun i => ((en[i]?.getD 0 : ℕ) : ℚ) / 10^18
  let g := energy 0 + hi*a*energy 2
  let u := energy 1 + lo*a*(a*energy 3+energy 4)
  let margin := (2*x/(1+2*x)-1/10^10)*(u-fee)-g-1/10^14
  shape rows n least && decide ((n = 6 ∨ n = 16) ∧ 0 < x ∧ 1/5 < p ∧ p < 1 ∧ 0 < c ∧
      0 < e ∧ e ≤ 1/5 ∧ c*(1+e) < 1 ∧ h = max 1 (2-1/x) ∧ h < 4/3 ∧
      en.length = 5 ∧ vals.length = m+1 ∧ 0 < fee ∧
      (if h = 1 then Gaussian.upper b (p+1/2) root
        else (2*b/h)^2 < 1/2 ∧ Gaussian.upper b p root) ∧
      (if hi = 0 then lo = 0 ∧ energy 2 = 0 ∧ energy 3 = 0 ∧ energy 4 = 0
        else Gaussian.lower a p lo ∧ Gaussian.upper a p hi) ∧
      (cost:ℚ) ≤ fee*10^12 ∧ fee*10^12 < (cost+1:ℚ) ∧
      (gain:ℚ) ≤ margin*10^12 ∧ margin*10^12 < (gain+1:ℚ) ∧ 0 < gain)

theorem estimates :
    (3:ℕ)^20 * 10^24 < 50^21 ∧ (100:ℕ)^2*10^4 < 10^10 ∧
    (2080069/5000000:ℚ) < 416018/10^6 ∧ (698899/500000:ℚ) < 13979/10^4 ∧
    (164399/125000:ℚ) < 328799/250000 := by decide +kernel

theorem mixed : check (2080069/5000000) (19/40) (1/5) (1) (0) (0) (604735006376127703/1000000000000000000)
    [[1000, 210681653, -1906530403, 8957782443, -23954096030, 37758034199, -34718988072, 17234695241, -3571580033], [61324682, -1482681042, 10870342677, -37028017825, 63128756491, -51693659813, 16165598484], [-122649365, 2911569985, -19637110564, 56014255971, -70167254172, 30752936092], [61324682, -1639570346, 10310352243, -24715128910, 21176567256, -1716052917], [-230622, 308200, -226765], [-10790, -21193], [-37692], []]
    [3393895367742459053, 7531873047869222803, 0, 0, 0] [158846772293126421, 51121653814182965, 18422131687318720, 7127593909059208, 2891989554231356, 1213410641083009, 521834374526262, 228678787918931, 101702055397498, 45770614290609, 20800306012625, 9529655653576, 4396090652212, 2039906674507, 951404832685, 445710622971, 209625212956, 98934003900, 46837976703, 22236392704, 10583445011, 5048765695, 2413520615, 1155973053, 554635749]
    16 999 58911258162 259928 = true := by decide +kernel

theorem even : check (698899/500000) (31/40) (1/5) (897798/698899) (0) (0) (107861462077325511/200000000000000000)
    [[10000000, 4380943, -18474407, 37023845, -19064935], [10688420, -34941625, 181318215, -117762122], [-17775411, 84321456, -209711743], [2272976, -59392827], [-1010659, 2799766, -2418896], [-525771, 637300], [-60803], []]
    [1855980915339727817, 2532400126443491063, 0, 0, 0] [113779724874390413, 5108059090778779, 542643811676374, 78887355728344, 13588768601595, 2605807051620, 538160604114, 117353829967, 26677472798, 6266915256, 1511850594, 372821957, 93649317, 23896273, 6180672, 1617562, 427745]
    6 4749192 12523527703 843249 = true := by decide +kernel

theorem dual : check (164399/125000) (9/13) (1/10) (203798/164399) (63030657408253761/125000000000000000) (504245259266030089/1000000000000000000) (39315976046650131/62500000000000000)
    [[10000000, 2746915, -13445501, 4897174, 12980800, -7999978], [5581039, -39402472, 105565544, -58070867], [-19084272, 30208714, -51389366], [7229464, 8845937, -53263777], [70134, -14937, -389721], [-77905, 180613], [-65327], [3477637, 648217, 84985, 56643, 65441, -18104]]
    [1149335459739172235, 1566379908076663815, 240357183063826048, 327272381214412498, 506604835819914853] [70773294022553241, 3989932180055300, 526371484649418, 94479523879828, 20024981321327, 4714383435108, 1193456042758, 318641708681, 88608378154, 25444906631, 7499298479, 2258222239, 692377580, 215568679, 68009786, 21704793, 6997280]
    6 1696308 10708182281 508519 = true := by decide +kernel

#print axioms estimates
#print axioms mixed
#print axioms even
#print axioms dual
end Poisson.WallRich
