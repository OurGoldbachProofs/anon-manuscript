import VizingCartesianDominationSystems.VcdCritical
import VizingCartesianDominationSystems.VcdColors
import VizingCartesianDominationSystems.VcdResidual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {p q c : V} {R : W → Finset V} {z : W → V} {M : Finset W}

def Request (G : SimpleGraph V) (H : SimpleGraph W) (M : Finset W) (R : W → Finset V)
    (p q : V) (y : W) : Prop :=
  2 ≤ (R y).card ∨ p ∈ R y ∨
    (∃ v ∈ R y, Near G v p ∧ ¬ Near G v q) ∧
      (y ∉ M ∨ ∃ t, Near H y t ∧ t ∉ M ∧ q ∈ R t)

theorem request_pos {y : W} (h : Request G H M R p q y) : 0 < (R y).card := by
  rcases h with h|h|⟨⟨v,hv,_⟩,_⟩
  · omega
  · exact Finset.card_pos.mpr ⟨_,h⟩
  · exact Finset.card_pos.mpr ⟨v,hv⟩

theorem request_cost (hpq : p ≠ q) {y : W}
    (a : Request G H M R p q y) (b : Request G H M R q p y) : 2 ≤ (R y).card := by
  by_contra! h
  have hu := (Finset.card_le_one (s := R y)).mp (by omega)
  unfold Request Near at a b
  grind

theorem request_fresh (hs : Supplies G H R z M)
    (hz : ∀ y, y ∉ M → z y = c) {y : W} {a : V}
    (hac : ¬ Near G a c) (hm : ¬ Hits G (R y) a) (hy : y ∉ M)
    (q : V) : Sees H (Request G H M R a q) y := by
  obtain ⟨t,ht,_,ha,_⟩ := hs y a (by rw [hz y hy]; exact hac) hm
  exact ⟨t,ht,Or.inr (Or.inl ha)⟩

variable [Fintype V]

theorem request_exclusive (hg : 3 ≤ gamma G) (he : Eligible G p q c)
    (hs : Supplies G H R z M) (hn : ∀ y, Near G c (z y))
    {y : W} (ha : ∀ x ∈ R y, x = q)
    (hy : y ∈ M ∨ q ∈ R y) : Sees H (Request G H M R p q) y := by
  obtain ⟨w,hw,hq⟩ := no_pair hg (z y) q
  have hne : w ≠ c := fun h => hw (h.symm ▸ hn y)
  have hp := (he.2.2.2 w hne).resolve_right hq
  have hm : ¬ Hits G (R y) w := by
    rintro ⟨x,hx,hew⟩
    exact hq (by rw [← ha x hx]; exact hew)
  obtain ⟨t,ht,_,hw',hu⟩ := hs y w hw hm
  refine ⟨t,ht,Or.inr (Or.inr ⟨⟨w,hw',hp,hq⟩,?_⟩)⟩
  by_cases hm' : y ∈ M
  · exact Or.inl (hu hm')
  · exact Or.inr ⟨y,turn H ht,hm',hy.resolve_left hm'⟩

end VizingCartesianDominationSystems
