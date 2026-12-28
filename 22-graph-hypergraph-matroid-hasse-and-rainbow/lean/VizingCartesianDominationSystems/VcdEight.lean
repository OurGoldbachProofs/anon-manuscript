import VizingCartesianDominationSystems.VcdSteiner

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem eighths (hd : Dominates (G.boxProd H) D) {P : Finset W} (hp : Pack H P) :
    8 * P.card * gamma G + 6 * cost H (missed H P) * gamma G ≤
      8 * D.card + (P.card + 2 * cost H (missed H P)) * twoMass G := by
  have i := left_count (steiner_tariff G) hd P
  have j := three_packing hd hp
  have k := first_count hp hd
  linarith only [i,j,k,mass_split D H P]

theorem ak_steiner (G : SimpleGraph V) (H : SimpleGraph W) :
    6 * gamma G * gamma H + rho H * (2 * gamma G + twoMass G) ≤
      8 * gamma (G.boxProd H) + 2 * gamma H * twoMass G := by
  obtain ⟨P,hp,hq⟩ := maximumPack H
  obtain ⟨D,hd,he⟩ := minimumSet (G.boxProd H)
  rw [← hd,← hq]
  have hh := extend_cost H P
  have h : twoMass G ≤ 3 * gamma G := by have := two_bound G; omega
  have hx := Nat.mul_le_mul_left (3 * gamma G - twoMass G) hh
  linarith only [eighths he hp,hx,congrArg (· * gamma H) (Nat.sub_add_cancel h),
    congrArg (· * (P.card + cost H (missed H P))) (Nat.sub_add_cancel h)]

end VizingCartesianDominationSystems
