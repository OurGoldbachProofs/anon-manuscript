import CernySynchronizingAndSpectralDescentSystems.CsaBoxes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

def billion : Nat := 1000000000

def doublingCheck (lo hi eta j lambda target : Nat) : Bool :=
  let a := 100000*lo
  let A := 100000*hi
  let b := billion-a
  let u := eta * 1000000
  let q := 2*(A-a+u)+b/8
  let T := topDiv ((a+q)^2) (2*billion) + 2*lambda
  let R := a/2-T
  let p := (j-1)*lambda + topDiv ((b-u)^j) (b^(j-1))
  decide (2 ≤ j ∧ 0 < u ∧ a < A ∧ A+u < billion ∧ q < b ∧
    168000000 ≤ T ∧ 2*T < a ∧ p < 2*R ∧
    p*R + (j-1)*lambda^2 + 2*target*billion < R^2)

def lowerSchedule : Bool :=
  doublingCheck 4900 5404 4 774 9020 220000 &&
  doublingCheck 5404 5850 5 514 18040 220000 &&
  doublingCheck 5850 6228 6 350 36080 220000 &&
  doublingCheck 6228 6529 8 220 72160 220000 &&
  doublingCheck 6529 6691 10 146 144320 220000

def upperSchedule : Bool :=
  doublingCheck 5010 5506 5 560 17660 150000 &&
  doublingCheck 5506 5933 6 382 35320 150000 &&
  doublingCheck 5933 6280 8 238 70640 150000 &&
  doublingCheck 6280 6536 11 146 141280 150000 &&
  doublingCheck 6536 6688 15 90 282560 150000

theorem schedules_verified : lowerSchedule = true ∧ upperSchedule = true := by decide +kernel

def fixedLoss (z : Nat) : Nat → Nat
  | 0 => unitBox
  | n+1 => stepBox (fixedLoss z n) z

theorem loss_verified :
    1000 * fixedLoss (259*unitBox/10000) 10 < 664*unitBox ∧
    1000 * fixedLoss (609*unitBox/10000) 8 < 510*unitBox ∧
    1000 * fixedLoss (669*unitBox/10000) 8 < 499*unitBox := by decide +kernel

-- Comparisons in units of one billionth unless the denominator is shown.
def scalarChecks : Bool :=
  let M := billion
  let c := 2100000
  let k := 2205
  let delta := 211112
  let A := 108000000
  let g := 168000000
  let small := 26000000
  let mid := 41000000
  let l := 61000000
  let high := 67000000
  let save := fun h => (M-c)*(M/4-h)^2
  decide (
    19*M < delta*90000 ∧ 2*M > delta*6300 ∧
    332*668*10000 < 2*1109*1000^2 ∧
    204*1000^2 + 4*204^3 > 3*204^2*1000 + 112800000 ∧
    72*A < 4*M + 195^2*(M/10000) ∧ A*c > delta*M ∧ M > 1800*delta ∧
    c^2 = 2*k*M ∧ M^2+5*c^2 < 6*M*g ∧ 100*(M^2-c^2) > 99*M^2 ∧
    2*small+g = 220000000 ∧ 2*delta*M^2 < save 220000000 ∧
    3*(M-c)*30*33 > small*100000 ∧
    2*(small-12*k) > 51800000 ∧ g+10*k < 168030000 ∧
    3*k*100000 < 26*small ∧ 4*251*99974^3 > 1000*100000^3 ∧
    251*c^2*M < 3*1000*small^2*546000 ∧
    2*(delta+546000)*M^2 < save (mid+168030000) ∧
    251*c*M^2 < 3*1000*mid^2*A ∧ 2*delta*M^2 < save (l+168030000) ∧
    2*(l-10*k) > 121800000 ∧ 11*k*10000 < 4*l ∧
    530*c*M*10000^3 < 3*8*13*9996^3*l^2 ∧
    2*delta*M^2 < 2*95*1500000*M^2/1000 + save (high+168030000) ∧
    2*(high-10*k) > 133800000 ∧
    8*1125 < 9020 ∧ 8*k < 17660 ∧
    M+2*c ≤ 6*g ∧ 6680 < 6691 ∧ 6680 < 6688 ∧
    delta < 220000 ∧ 18000*delta < 18000*150000 + (1000-18*13)*1500000)

theorem scalars_verified : scalarChecks = true := by decide +kernel

theorem cubic_coefficient :
    compactCertificate = true ∧ scalarChecks = true ∧
    lowerSchedule = true ∧ upperSchedule = true ∧
    1109 * 90000 + 19 * 10000 = 10000 * 10000 ∧
    1109 * 1000 < 111 * 10000 := by
  exact ⟨compact_verified,scalars_verified,schedules_verified.1,schedules_verified.2,
    by decide,by decide⟩

end CernySynchronizingAndSpectralDescentSystems
