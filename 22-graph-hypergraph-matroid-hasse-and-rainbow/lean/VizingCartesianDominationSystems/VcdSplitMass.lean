import VizingCartesianDominationSystems.VcdPackBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem capped_second (hd : Dominates (G.boxProd H) D) (y : W) :
    2 * gamma G ≤ min (loadAt (flipSet D) y) (gamma G) + mass D (ball H y) + rho G := by
  have := second hd y
  have := layer hd y
  omega

theorem capped_sum (hd : Dominates (G.boxProd H) D) {P : Finset W} (hp : Pack H P) :
    P.card * (2 * gamma G) ≤
      (∑ y ∈ P, min (loadAt (flipSet D) y) (gamma G)) + mass D (cloud H P) + P.card * rho G := by
  have h := Finset.sum_le_sum (s := P) fun y _ => capped_second hd y
  rw [const_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, const_sum, packed_mass hp] at h
  exact h

end VizingCartesianDominationSystems
