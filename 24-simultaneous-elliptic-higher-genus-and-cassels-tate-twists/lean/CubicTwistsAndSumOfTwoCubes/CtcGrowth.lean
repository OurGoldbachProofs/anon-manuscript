module
public import CubicTwistsAndSumOfTwoCubes.CtcCensus
public import CubicTwistsAndSumOfTwoCubes.CtcBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

/-- Product in the basis 1, w with w² + w + 1 = 0. -/
def timesW (p : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1*y.1 + (p - x.2*y.2%p)) % p,
    (x.1*y.2 + x.2*y.1 + (p - x.2*y.2%p)) % p)

def powerW (p : ℕ) (x : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 => timesW p x (powerW p x k)

/-- For t³ = 17 and u = 1/53, evaluate
    (8-3t) u ((8-3wt)(8-3w²t)²)^((p+1)/3). -/
def centralValue (p t u : ℕ) : ℕ × ℕ :=
  let b := (8,p - 3*t%p)
  let c := ((8+3*t)%p,3*t%p)
  let z := timesW p b (timesW p c c)
  timesW p (((8+(p-3*t%p))*u)%p,0) (powerW p z ((p+1)/3))

def centralTest (p t u i : ℕ) : Prop :=
  p.Prime ∧ p%3 = 2 ∧ t^3%p = 17%p ∧ 53*u%p = 1 ∧
    centralValue p t u = powerW p (0,1) i

instance (p t u i : ℕ) : Decidable (centralTest p t u i) := by
  unfold centralTest
  infer_instance

theorem growth_symbols :
    centralTest 11 8 5 1 ∧ centralTest 29 12 23 2 ∧
    centralTest 71 66 67 1 ∧ centralTest 83 51 47 0 := by decide +kernel

theorem growth_contrast :
    703681 = 17*53*71*11 ∧ 1855159 = 17*53*71*29 ∧ 74783 = 17*53*83 ∧
    11*71%9 = 8*83%9 ∧ 29*71%9 = 8*83%9 ∧
    (1+1+3-0)%3 = 2 ∧ (2+1+3-0)%3 = 0 := by decide +kernel

theorem growth_points :
    SumCubes 703681 ∧ SumCubes 1855159 ∧ SumCubes 74783 ∧ SumCubes 12650 :=
  ⟨realize 1056482016314927862283912601 (-129343513709338025217965729)
      11870552667948844693874778 (by decide) (by decide +kernel),
    realize 2385815903 1220613193 20247426 (by decide) (by decide +kernel),
    realize 368117 230147 9398 (by decide) (by decide +kernel),
    realize 10420550360899111 5275711681700489 465790230214218 (by decide) (by decide +kernel)⟩

end CubicTwistsAndSumOfTwoCubes
