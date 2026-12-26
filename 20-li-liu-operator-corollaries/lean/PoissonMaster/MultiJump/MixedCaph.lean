import PoissonMaster.MultiJump.MixedProfile
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace PoissonMaster.MultiJump.Mixed
open PoissonMaster.MultiJump.Integrals
def capHGap := minus (prod hh capH) hBase

def capHGrid (a b d c : ℕ) : Bool :=
  let f := mul (c:ℚ) capHGap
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
theorem capHCheck : capHGrid 0 1 16 25000000000000000000000000000000 = true ∧
    capHGrid 1 2 16 25000000000000000000000000000000 = true ∧
    capHGrid 2 3 16 25000000000000000000000000000000 = true ∧
    capHGrid 3 4 16 25000000000000000000000000000000 = true ∧
    capHGrid 4 5 16 25000000000000000000000000000000 = true ∧
    capHGrid 5 6 16 25000000000000000000000000000000 = true ∧
    capHGrid 6 7 16 25000000000000000000000000000000 = true ∧
    capHGrid 7 8 16 25000000000000000000000000000000 = true := by decide +kernel
end PoissonMaster.MultiJump.Mixed
