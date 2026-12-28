import VizingCartesianDominationSystems.VcdRows
import VizingCartesianDominationSystems.VcdExtract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem project_ball (hd : Dominates (G.boxProd H) D) (y : W) :
    Dominates G (project D (ball H y)) := by
  intro x
  obtain ⟨⟨u,v⟩, hu, hn⟩ := hd (x,y)
  rcases (product_near G H).mp hn with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact ⟨u, (projects D).mpr ⟨_, (in_ball H).mpr (near_self H _), hu⟩, e⟩
  · exact ⟨_, (projects D).mpr ⟨_, (in_ball H).mpr e, hu⟩, near_self G _⟩

theorem layer (hd : Dominates (G.boxProd H) D) (y : W) :
    gamma G ≤ mass D (ball H y) :=
  (gamma_le G (project_ball hd y)).trans (project_size D _)

theorem vertical (hd : Dominates (G.boxProd H) D) {T : Finset W} {x : V}
    (hx : x ∈ missed G (project D T)) : Covers H T (row D x) := by
  intro y hy
  obtain ⟨⟨u,v⟩, hu, hn⟩ := hd (x,y)
  rcases (product_near G H).mp hn with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact ((in_missed G).mp hx ⟨u,(projects D).mpr ⟨_,hy,hu⟩,e⟩).elim
  · exact ⟨v,in_row.mpr hu,e⟩

omit [Fintype W] in
theorem singleton_proj (D : Finset (V × W)) (y : W) :
    project D {y} = row (flipSet D) y := by
  ext x
  simp [projects, in_row, flip_mem]

noncomputable def debt (G : SimpleGraph V) (D : Finset (V × W)) (y : W) :=
  missed G (row (flipSet D) y)

theorem debt_rows (hd : Dominates (G.boxProd H) D) (y : W) :
    debt G D y ⊆ project D (ball H y) := by
  intro x hx
  unfold debt at hx
  rw [← singleton_proj] at hx
  obtain ⟨v, hv, hn⟩ := vertical hd hx y (Finset.mem_singleton_self _)
  exact (projects D).mpr ⟨v, (in_ball H).mpr hn, in_row.mp hv⟩

theorem debt_bound (hd : Dominates (G.boxProd H) D) (y : W) :
    (debt G D y).card + loadAt (flipSet D) y ≤ mass D (ball H y) := by
  classical
  let A := row (flipSet D) y
  have hj : Disjoint (debt G D y) A := Finset.disjoint_left.mpr fun _ hx ha =>
    (in_missed G).mp hx (hits_self G ha)
  have hs : A ⊆ project D (ball H y) := by
    intro x hx
    exact (projects D).mpr ⟨y, (in_ball H).mpr (near_self H _), flip_mem.mp (in_row.mp hx)⟩
  rw [loadAt, ← Finset.card_union_of_disjoint hj]
  exact (Finset.card_le_card (Finset.union_subset (debt_rows hd y) hs)).trans (project_size D _)

theorem second (hd : Dominates (G.boxProd H) D) (y : W) :
    2 * gamma G ≤ loadAt (flipSet D) y + mass D (ball H y) + rho G := by
  have a : gamma G ≤ loadAt (flipSet D) y + cost G (debt G D y) :=
    extend_cost G _
  have b := pairs G (debt G D y)
  have c := debt_bound hd y
  omega

end VizingCartesianDominationSystems
