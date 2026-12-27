import SerreConjectureIITrialityAndExceptional.SctRootPairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def reflection (x y : Vec) := x - (dot x y / 4) • y

theorem closed {x y : Vec} (hx : IsRoot x) (hy : IsRoot y) : IsRoot (reflection x y) := by
  have t := Int.mul_ediv_cancel' (dotFour hx hy)
  obtain ⟨nx,sx,a,ax⟩ := (lattice x).mp hx
  obtain ⟨ny,sy,b,by'⟩ := (lattice y).mp hy
  rw [reflection,lattice]
  refine ⟨?_,?_,a - dot x y / 4 * b,fun i => ?_⟩
  · rw [normSub,nx,ny]
    linear_combination (2*(dot x y/4)) * t
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    exact dvd_sub sx (dvd_mul_of_dvd_right sy _)
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show x i - dot x y / 4 * y i - (a - dot x y / 4 * b) =
        x i - a - dot x y / 4 * (y i - b) by ring]
    exact dvd_sub (ax i) (dvd_mul_of_dvd_right (by' i) _)

theorem fullSystem (x y : Vec) (hx : x ∈ roots) (hy : y ∈ roots) :
    dot x x = 8 ∧ dot x y ∈ ([-8,-4,0,4,8] : List ℤ) ∧ reflection x y ∈ roots := by
  rw [membership] at hx hy
  exact ⟨((lattice _).mp hx).1, inner hx hy, (membership _).mpr (closed hx hy)⟩

end SerreConjectureIITrialityAndExceptional.E8
