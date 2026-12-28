import VizingCartesianDominationSystems.VcdMatchCenters
import VizingCartesianDominationSystems.VcdTariffCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem steiner_tariff (G : SimpleGraph V) : Tariff G 3 (twoMass G) := by
  intro S
  obtain ⟨T,_,h,ht⟩ := trim G S
  obtain ⟨P,hp,hk,hi⟩ := extractPack G T
  have := limited_cover G h hk hp
  omega

theorem steiner_blocks (hd : Dominates (G.boxProd H) D) :
    3 * gamma G * gamma H ≤ 4 * D.card + twoMass G * gamma H := by
  have ht := global_count (steiner_tariff G) hd
  linarith only [ht]

theorem three_layer (hd : Dominates (G.boxProd H) D) (y : W) :
    3 * gamma G ≤ 2 * loadAt (flipSet D) y + mass D (ball H y) + twoMass G := by
  have a : gamma G ≤ loadAt (flipSet D) y + cost G (debt G D y) :=
    extend_cost G _
  have i := steiner_tariff G (debt G D y)
  have c := debt_bound hd y
  omega

theorem three_packing (hd : Dominates (G.boxProd H) D) {P : Finset W} (hp : Pack H P) :
    P.card * (3 * gamma G) ≤ 2 * mass D P + mass D (cloud H P) + P.card * twoMass G := by
  have hh := Finset.sum_le_sum (s := P) fun y _ => three_layer hd y
  rw [const_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, const_sum,
    ← Finset.mul_sum,packed_mass hp] at hh
  exact hh

end VizingCartesianDominationSystems
