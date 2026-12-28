import VizingCartesianDominationSystems.VcdCycles
import VizingCartesianDominationSystems.VcdTrees

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

theorem no_center {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (h : ∀ x, ∃ y, ¬ Near G y x) : 2 ≤ gamma G := by
  by_contra! hsmall
  obtain ⟨D,he,hd⟩ := minimumSet G
  have hpos := gamma_pos G
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
  obtain ⟨y,hy⟩ := h x
  obtain ⟨z,hz,hn⟩ := hd y
  exact hy ((Finset.mem_singleton.mp hz) ▸ hn)

theorem tight_square {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hs : Sharp G G) (hn : ∀ x, ∃ y, ¬ Near G y x)
    {D : Finset (V × V)} (hd : Dominates (G.boxProd G) D) (hc : D.card ≤ 4) :
    gamma G = 2 ∧ gamma (G.boxProd G) = 4 ∧ gamma (G.boxProd G) = gamma G * gamma G := by
  have h := no_center G hn
  have k := (gamma_le _ hd).trans hc
  unfold Sharp at hs
  have w : gamma G = 2 := by nlinarith
  rw [w] at hs
  rw [w]
  omega

end VizingCartesianDominationSystems
