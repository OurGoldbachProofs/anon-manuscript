import VizingCartesianDominationSystems.VcdSplitPacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem supports (H : SimpleGraph W) (D : Finset (V × W)) (y : W)
    (h : 0 < mass D (ball H y)) : Hits H (project (flipSet D) Finset.univ) y := by
  have he : ∃ z ∈ ball H y, 0 < loadAt (flipSet D) z := by
    by_contra! hn
    have hh : mass D (ball H y) = 0 := Finset.sum_eq_zero fun z hz =>
      Nat.eq_zero_of_le_zero (hn _ hz)
    omega
  obtain ⟨z,hz,hu⟩ := he
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hu
  exact ⟨z,(projects _).mpr ⟨x,Finset.mem_univ _,in_row.mp hx⟩,(in_ball H).mp hz⟩

theorem plus_one (h : gamma G ≤ rho G + 1) (H : SimpleGraph W) : Sharp G H := by
  by_cases he : gamma G ≤ rho G
  · exact sharp_pack (le_antisymm (rho_le G) he) H
  obtain ⟨D,hd,hD⟩ := minimumSet (G.boxProd H)
  obtain ⟨P,hp,hc⟩ := maximumPack G
  obtain ⟨E,ht,hu⟩ := hou_lu_split hD hp
  have h1 : Dominates H (project (flipSet E) Finset.univ) :=
    fun y => supports H E y (by have := hu y; omega)
  have h2 := (gamma_le H h1).trans (project_size _ _)
  rw [mass_all,flip_card] at h2
  unfold Sharp
  rw [← hd,show gamma G = P.card + 1 by omega,Nat.add_mul,one_mul]
  omega

theorem rank_four_pack (h : gamma G = 4) (hp : 3 ≤ rho G) (H : SimpleGraph W) : Sharp G H :=
  plus_one (by omega) H

end VizingCartesianDominationSystems
