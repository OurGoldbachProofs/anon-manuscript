import Poisson.MixedProfile
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace Poisson.Mixed
open Poisson.Integrals
def upperGap := minus (prod (prod (prod R0 R0) W) upperPoly) (prod h h)

def upperGrid (a b d c : ℕ) : Bool :=
  let f := mul (c:ℚ) upperGap
  let w := f.map Rat.num
  let base := (2:ℕ)^3072
  let x : ℤ := a+b*base
  let y : ℤ := d*(1+base)
  let t := (w.foldr (fun z (v,p) => (x*v+z*p,y*p)) (0,1)).1
  f.all (fun i => i.den == 1) &&
    decide (0 < c ∧ 0 < d ∧ a ≤ b ∧ b ≤ d ∧ d ≤ 64 ∧ 0 < t ∧
      cost w < 2^1700 ∧ w.length ≤ 160 ∧ (2:ℕ)^1700*128^160 < base/2) &&
    (List.range w.length).all fun i =>
      let z := (t.natAbs >>> (3072*i)) % base
      decide (0 < z ∧ z < base/2)
theorem upperCheck : upperGrid 0 1 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 1 2 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 2 3 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 3 4 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 4 5 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 5 6 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 6 7 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 7 8 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 8 9 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 9 10 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 10 11 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 11 12 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 12 13 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 13 14 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 14 15 32 6250000000000000000000000000000000000000000000000000000 = true ∧
    upperGrid 15 16 32 6250000000000000000000000000000000000000000000000000000 = true := by decide +kernel
#print axioms upperCheck
end Poisson.Mixed
