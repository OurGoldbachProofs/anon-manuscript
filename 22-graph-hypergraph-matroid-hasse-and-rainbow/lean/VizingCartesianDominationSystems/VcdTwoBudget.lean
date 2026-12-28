import VizingCartesianDominationSystems.VcdImprovement
import VizingCartesianDominationSystems.VcdSun

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem sharp_comm : Sharp G H ↔ Sharp H G := by
  unfold Sharp
  rw [gamma_comm G H, mul_comm]

theorem suen_tarr (G : SimpleGraph V) (H : SimpleGraph W) :
    gamma G * gamma H + min (gamma G) (gamma H) ≤ 2 * gamma (G.boxProd H) := by
  by_cases h : gamma G ≤ 3
  · have i : gamma G * gamma H ≤ gamma (G.boxProd H) := small h H
    by_cases hh : gamma H = 0
    · simp [hh]
    have j := Nat.mul_le_mul_left (gamma G) (show 1 ≤ gamma H by omega)
    rw [mul_one] at j
    omega
  have i := aliabadi_krop G H
  have j := Nat.mul_le_mul_right (gamma H) (show 3 ≤ gamma G by omega)
  linarith only [i,j,min_le_right (gamma G) (gamma H)]

theorem zerbib (G : SimpleGraph V) (H : SimpleGraph W) [Nonempty V] [Nonempty W] :
    gamma G * gamma H + max (gamma G) (gamma H) ≤ 2 * gamma (G.boxProd H) := by
  have hp := gamma_pos G
  have hq := gamma_pos H
  by_cases h : gamma G ≤ 3 ∨ gamma H ≤ 3
  · have h1 : gamma G * gamma H ≤ gamma (G.boxProd H) :=
      h.elim (fun g => small g H) (fun k => sharp_comm.mpr (small k G))
    have i := Nat.mul_le_mul_right (gamma H) hp
    have j := Nat.mul_le_mul_left (gamma G) hq
    change 1 * gamma H ≤ _ at i
    change gamma G * 1 ≤ _ at j
    rw [one_mul] at i
    rw [mul_one] at j
    omega
  push Not at h
  have i := aliabadi_krop G H
  have j := Nat.mul_le_mul_right (gamma H) (show 3 ≤ gamma G by omega)
  have k := Nat.mul_le_mul_left (gamma G) (show 3 ≤ gamma H by omega)
  rw [max_def]
  split <;> linarith only [i,j,k]

end VizingCartesianDominationSystems
