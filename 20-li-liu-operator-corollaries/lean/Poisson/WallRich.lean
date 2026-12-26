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

/-- Coefficient on the simplex times the unit interval, scaled by (6!)². -/
def entry (a b t i j k l : ℕ) : ℤ :=
  fall a i * fall b j * fall (6-a-b) k * fall t l *
    fall (6-i-j-k) (6-i-j-k) * fall (6-l) (6-l)

abbrev Row := List ℤ

def test (a b t : ℕ) (data : List Row) (bound : ℕ) : Bool :=
  let part := fun (r : Row) (j k l : ℕ) =>
    (r.zipIdx.foldl (fun w u =>
      let c := entry a b t u.2 j k l
      let d := (u.2+1:ℕ) * c - j * entry a b t (u.2+1) (j-1) k l
      (w.1+u.1*c,w.2+u.1*d)) ((0,0) : ℤ × ℤ))
  let x := data[0]?.getD []
  let y := data[1]?.getD []
  let z := data[2]?.getD []
  let terms := [part x 0 0 0, part y 2 0 0, part y 0 2 1, part z 3 0 0, part z 0 3 2]
  decide ((bound:ℤ)*720^2 ≤ (terms.map Prod.fst).sum ∧
    (bound:ℤ)*720^2 ≤ (terms.map Prod.snd).sum)

def shape (rows : List Row) (bound : ℕ) : Bool :=
  decide (0 < bound ∧ rows.length = 6 ∧ (rows[0]?.getD []).length ≤ 7 ∧
    (rows[1]?.getD []).length ≤ 5 ∧ (rows[2]?.getD []).length ≤ 4 ∧
    (rows.flatten.map Int.natAbs).sum < 100*10^7) &&
  (List.range 7).all fun a => (List.range (7-a)).all fun b =>
    (List.range 7).all fun t => test a b t rows bound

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
  shape rows least && decide (n = 6 ∧ 0 < x ∧ 1/5 < p ∧ p < 1 ∧ 0 < c ∧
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
    (208011/500000:ℚ) < 416052/10^6 ∧ (13979/10000:ℚ) < 139798/10^5 ∧
    (328799/250000:ℚ) < 13152/10^4 := by decide +kernel

theorem mixed : check (208011/500000) (19/40) (1/5) (1) (0) (0) (604735006376127703/1000000000000000000)
    [[10000000, 29887339, -38275161, 16759567], [23550469, -100506984, 38928099], [-33450469, 76505403], [-115222, -204841, 51889], [64102, -178643], []]
    [11427455314162673554, 25361791722310646614, 0, 0, 0] [540600591540757472, 172274521447727938, 62025576235639350, 24016685462065574, 9753128217938070, 4094907089342192, 1761853601201399, 772320760795621, 343550406087537, 154634217052266, 70279098856426, 32200128284686, 14854630286248, 6893094328746, 3214947677721, 1506133432798, 708360081447, 334314382267, 158272606042, 75139732648, 35762657353, 17060243325, 8155456171, 3906089751, 1874129906]
    6 100000 200123377888 7766067 = true := by decide +kernel

theorem even : check (13979/10000) (3/4) (1/5) (17958/13979) (0) (0) (140210431905067697/250000000000000000)
    [[10000000, -3333951, 9699246, -6362560], [-261127, 24600615, -26112802], [-5601230, -29238226], [-229802, 540943, -752170], [-180956, 219601], []]
    [1151428568266346006, 1571130066127033692, 0, 0, 0] [68640490111089410, 3122119460221181, 335639093719663, 49300868414597, 8568586322989, 1655945789054, 344329623143, 75539913080, 17264645964, 4075343531, 987454966, 244477073, 61634464, 15779934, 4094081, 1074560, 284916]
    6 4137643 7858028819 896223 = true := by decide +kernel

theorem dual : check (328799/250000) (9/13) (1/10) (407598/328799) (100849518258389843/200000000000000000) (15757737227873413/31250000000000000) (125810939954399007/200000000000000000)
    [[10000000, -3391595, 976179, -10958785, 20774934, -9256686], [-2623225, -12957472, 71685169, -37652270], [-3906130, 11040326, -68051957], [-44068, 183796, -407175], [58004, -52713], [3087450, 580682, 57247, 63676, 20636, 18427]]
    [904583664289008451, 1232823905074371437, 189105010666846951, 257491285130138842, 398575833570171873] [55695983498498161, 3125675830737481, 412317094483573, 74130857626034, 15748440417070, 3716808730282, 943228800706, 252420941804, 70346408863, 20241441241, 5976759472, 1802818309, 553616805, 172615247, 54531006, 17424587, 5623819]
    6 1050388 8425705956 650896 = true := by decide +kernel

#print axioms estimates
#print axioms mixed
#print axioms even
#print axioms dual
end Poisson.WallRich
