import VizingCartesianDominationSystems.VcdIsolates
import VizingCartesianDominationSystems.VcdBonus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem clean_row (hd : Dominates (G.boxProd H) D) {y : W} {x : V}
    (hx : x ∈ debt G D y)
    (ha : Alone G (outside (project D (ball H y)) (row (flipSet D) y)) x) :
    y ∉ row D x ∧ Covers H (ball H y) (row D x) := by
  have n := (in_missed G).mp hx
  refine ⟨fun h => n (hits_self G (in_row.mpr (flip_mem.mpr (in_row.mp h)))),?_⟩
  intro z hz
  obtain ⟨⟨u,v⟩, hu, he⟩ := hd (x,z)
  rcases (product_near G H).mp he with ⟨e,rfl⟩|⟨e,rfl⟩
  · have hh : x = u := ha u (selected.mpr ⟨(projects D).mpr ⟨_,hz,hu⟩,
      fun h => n ⟨u,h,e⟩⟩) e
    subst u
    exact hits_self H (in_row.mpr hu)
  · exact ⟨v,in_row.mpr hu,e⟩

theorem clean_set (hd : Dominates (G.boxProd H) D) (y : W) :
    ∃ P : Finset V, Pack G P ∧
      (∀ x ∈ P, y ∉ row D x ∧ Covers H (ball H y) (row D x)) ∧
      2 * gamma G ≤ P.card + loadAt (flipSet D) y + mass D (ball H y) := by
  let A := row (flipSet D) y
  let B := project D (ball H y)
  have hs : A ⊆ B := fun _ hx =>
    (projects D).mpr ⟨y,(in_ball H).mpr (near_self H _),flip_mem.mp (in_row.mp hx)⟩
  have hsub : debt G D y ⊆ outside B A := fun _ hx =>
    selected.mpr ⟨debt_rows hd y hx,fun ha => (in_missed G).mp hx (hits_self G ha)⟩
  obtain ⟨P,hp,hk,ha,hb⟩ := clean_extract G _ _ hsub
  refine ⟨P,hk,fun x hx => clean_row hd (hp hx) (ha x hx),?_⟩
  have eq : select B (· ∈ A) = A := by
    ext u
    exact selected.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩
  have hh : A.card + (outside B A).card = B.card := by
    have := split_card B (· ∈ A)
    rw [eq] at this
    exact this
  have hm : B.card ≤ mass D (ball H y) := project_size _ _
  have hg : gamma G ≤ A.card + cost G (debt G D y) := extend_cost G A
  change 2 * gamma G ≤ P.card + A.card + _
  omega

end VizingCartesianDominationSystems
