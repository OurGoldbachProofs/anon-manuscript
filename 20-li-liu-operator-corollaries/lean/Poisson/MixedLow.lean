import Poisson.MixedProfile
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace Poisson.Mixed
open Poisson.Integrals
def lowGap := minus (prod hBase low) hh

def lowGrid (a b d c : ℕ) : Bool :=
  let f := mul (c:ℚ) lowGap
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
theorem lowCheck : lowGrid 0 1 16 100000000000000000000000000000000000000 = true ∧
    lowGrid 1 2 16 100000000000000000000000000000000000000 = true ∧
    lowGrid 2 3 16 100000000000000000000000000000000000000 = true ∧
    lowGrid 3 4 16 100000000000000000000000000000000000000 = true ∧
    lowGrid 4 5 16 100000000000000000000000000000000000000 = true ∧
    lowGrid 5 6 16 100000000000000000000000000000000000000 = true ∧
    lowGrid 6 7 16 100000000000000000000000000000000000000 = true ∧
    lowGrid 7 8 16 100000000000000000000000000000000000000 = true := by decide +kernel
#print axioms lowCheck
end Poisson.Mixed
