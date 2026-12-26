import PoissonMaster.MultiJump.MixedProfile
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Mixed
open PoissonMaster.MultiJump.Integrals
def lowGap := minus (prod hBase low) hh

def lowGrid (a b d c : ℕ) : Bool :=
  let f := mul (c:ℚ) lowGap
  let w := f.map Rat.num
  let base := (2:ℕ)^2048
  let x : ℤ := a+b*base
  let y : ℤ := d*(1+base)
  let t := (w.foldr (fun z (v,p) => (x*v+z*p,y*p)) (0,1)).1
  f.all (fun i => i.den == 1) &&
    decide (0 < c ∧ 0 < d ∧ a ≤ b ∧ b ≤ d ∧ d ≤ 32 ∧ 0 < t ∧
      cost w < 2^1200 ∧ w.length ≤ 100 ∧ (2:ℕ)^1200*64^100 < base/2) &&
    (List.range w.length).all fun i =>
      let z := (t.natAbs >>> (2048*i)) % base
      decide (0 < z ∧ z < base/2)
theorem lowCheck : lowGrid 0 1 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 1 2 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 2 3 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 3 4 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 4 5 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 5 6 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 6 7 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 7 8 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 8 9 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 9 10 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 10 11 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 11 12 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 12 13 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 13 14 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 14 15 32 100000000000000000000000000000000000000 = true ∧
    lowGrid 15 16 32 100000000000000000000000000000000000000 = true := by decide +kernel
end PoissonMaster.MultiJump.Mixed
