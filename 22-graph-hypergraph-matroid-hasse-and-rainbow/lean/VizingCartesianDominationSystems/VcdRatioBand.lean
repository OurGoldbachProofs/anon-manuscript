import VizingCartesianDominationSystems.VcdNoSmall
import VizingCartesianDominationSystems.VcdAliabadi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem lower_band (hd : Dominates (G.boxProd H) D)
    (h : 178875000 * D.card < 119370083 * gamma G * gamma H) :
    23 * gamma G ≤ 250 * rho G := by
  have hp : 0 < gamma H := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at h
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [h, thin_inequality hd, ak_asymmetric hd, Nat.zero_le (gamma G * gamma H)]

theorem upper_band (hd : Dominates (G.boxProd H) D)
    (h : 178875000 * D.card < 119370083 * gamma G * gamma H) :
    4 * rho H ≤ 3 * gamma H := by
  have hp : 0 < gamma G := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero, Nat.zero_mul] at h
    omega
  have i := (packing_bound G H).trans (gamma_le _ hd)
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [h,i,Nat.zero_le (gamma G * gamma H)]

theorem chord_bound {a b : ℕ} (hl : 23*b ≤ 250*a) (hu : 4*a ≤ 3*b) :
    10442*b*b + 119250*a*a ≤ 124471*a*b := by
  have hv : 477*a ≤ 454*b := by omega
  linarith only [Nat.mul_le_mul_right (454*b - 477*a) hl,
    congrArg (· * b) (Nat.sub_add_cancel hv), congrArg (· * a) (Nat.sub_add_cancel hv)]

end VizingCartesianDominationSystems
