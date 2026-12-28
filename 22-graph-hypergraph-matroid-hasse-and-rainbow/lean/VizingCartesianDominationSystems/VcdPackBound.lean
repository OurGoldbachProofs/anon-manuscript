import VizingCartesianDominationSystems.VcdLayers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem packed_mass {P : Finset W} (hp : Pack H P) (D : Finset (V × W)) :
    (∑ y ∈ P, mass D (ball H y)) = mass D (cloud H P) :=
  pack_weight H hp (loadAt (flipSet D))

theorem first_count {P : Finset W} (hp : Pack H P) (hd : Dominates (G.boxProd H) D) :
    P.card * gamma G ≤ mass D (cloud H P) := by
  rw [← packed_mass hp, ← const_sum]
  exact Finset.sum_le_sum fun y _ => layer hd y

theorem second_count {P : Finset W} (hp : Pack H P) (hd : Dominates (G.boxProd H) D) :
    P.card * (2 * gamma G) ≤ mass D P + mass D (cloud H P) + P.card * rho G := by
  have h := Finset.sum_le_sum (s := P) fun y _ => second hd y
  rw [const_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, const_sum, packed_mass hp] at h
  exact h

theorem packing_bound (G : SimpleGraph V) (H : SimpleGraph W) :
    rho H * gamma G ≤ gamma (G.boxProd H) := by
  obtain ⟨D,he,hd⟩ := minimumSet (G.boxProd H)
  obtain ⟨P,hp,hr⟩ := maximumPack H
  rw [← he, ← hr]
  exact (first_count hp hd).trans ((mass_mono D (Finset.subset_univ _)).trans (mass_all D).le)

theorem packing_max (G : SimpleGraph V) (H : SimpleGraph W) :
    max (gamma G * rho H) (rho G * gamma H) ≤ gamma (G.boxProd H) := by
  rw [mul_comm (gamma G)]
  exact max_le (packing_bound G H) ((packing_bound H G).trans (gamma_comm H G).le)

def Sharp (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  gamma G * gamma H ≤ gamma (G.boxProd H)

theorem sharp_pack (eq : rho G = gamma G) (H : SimpleGraph W) : Sharp G H := by
  unfold Sharp
  rw [← eq]
  exact (le_max_right _ _).trans (packing_max G H)

end VizingCartesianDominationSystems
