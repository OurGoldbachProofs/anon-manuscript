module

public import StructuralGraphsAndMatroidFlow.SpecArithmetic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V : Type*} {G : SimpleGraph V}

def Friendship (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → ∃! z, G.Adj x z ∧ G.Adj y z

lemma Friendship.pairing (h : Friendship G) {x : V} (hx : G.IsUniversal x) :
    (⊤ : (G.induce ({x}ᶜ : Set V)).Subgraph).IsPerfectMatching := by
  refine ⟨?_, fun _ => Set.mem_univ _⟩
  intro y _
  have hy : (y : V) ≠ x := y.2
  obtain ⟨z, hz, hu⟩ := h hy
  refine ⟨⟨z, hz.2.ne'⟩, hz.1, ?_⟩
  intro w hw
  exact Subtype.ext (hu w ⟨hw, hx (Ne.symm w.property)⟩)

variable [Fintype V] [DecidableRel G.Adj]

lemma Friendship.card (h : Friendship G) {x y : V} (hne : x ≠ y) :
    Fintype.card (G.commonNeighbors x y) = 1 := by
  obtain ⟨z, hz, hu⟩ := h hne
  exact Fintype.card_eq_one_iff.mpr ⟨⟨z, hz⟩, fun w => Subtype.ext (hu _ w.2)⟩

lemma Friendship.degree_le (h : Friendship G) {x y : V} (ha : ¬ G.Adj x y) :
    G.degree x ≤ G.degree y := by
  have ex (u : G.neighborSet x) : ∃ v : G.neighborSet y, G.Adj u v := by
    have hn : (u : V) ≠ y := by rintro e; exact ha (e ▸ (show G.Adj x u from u.2))
    obtain ⟨v, hv, -⟩ := h hn
    exact ⟨⟨v, hv.2⟩, hv.1⟩
  choose f hf using ex
  rw [← G.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  apply Fintype.card_le_of_injective f
  intro u v he
  have hn : x ≠ (f v : V) := by
    rintro e
    exact ha (e.symm ▸ (show G.Adj (f v) y from (show G.Adj y (f v) from (f v).2).symm))
  have hu := hf u
  rw [he] at hu
  exact Subtype.ext ((h hn).unique ⟨u.2, hu.symm⟩ ⟨v.2, (hf v).symm⟩)

lemma Friendship.degree_eq (h : Friendship G) {x y : V} (ha : ¬ G.Adj x y) :
    G.degree x = G.degree y :=
  le_antisymm (h.degree_le ha) (h.degree_le fun e => ha e.symm)

lemma Friendship.regular (h : Friendship G) (hn : ∀ x, ¬ G.IsUniversal x)
    (x y : V) : G.degree x = G.degree y := by
  by_cases hxy : G.Adj x y
  · have na (u : V) : ∃ v, u ≠ v ∧ ¬ G.Adj u v := by
      have hh := hn u
      unfold IsUniversal at hh
      push Not at hh
      exact hh
    obtain ⟨a, hx, hxa⟩ := na x
    obtain ⟨b, hy, hyb⟩ := na y
    by_cases hya : G.Adj y a
    · by_cases hxb : G.Adj x b
      · have hab : ¬ G.Adj a b := fun e => hy ((h hx).unique ⟨hxy, hya.symm⟩ ⟨hxb, e⟩)
        rw [h.degree_eq hxa, h.degree_eq hyb, h.degree_eq hab]
      · rw [h.degree_eq hxb, h.degree_eq hyb]
    · rw [h.degree_eq hxa, h.degree_eq hya]
  · exact h.degree_eq hxy

/-- The center exists on every nonempty finite friendship graph. Its
complementary induced subgraph is itself a perfect matching. -/
theorem friendship [Nonempty V] (h : Friendship G) :
    ∃ x, G.IsUniversal x ∧
      (⊤ : (G.induce ({x}ᶜ : Set V)).Subgraph).IsPerfectMatching := by
  classical
  suffices ∃ x, G.IsUniversal x by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx, h.pairing hx⟩
  by_contra! hn
  let x : V := Classical.ofNonempty
  have hx := hn x
  unfold IsUniversal at hx
  push Not at hx
  obtain ⟨y, he, -⟩ := hx
  obtain ⟨z, ⟨hz, -⟩, -⟩ := h he
  have hd := hz.card_commonNeighbors_lt_degree
  rw [h.card hz.ne] at hd
  have hs : G.IsSRGWith (Fintype.card V) (G.degree x) 1 1 :=
    ⟨rfl, fun y => h.regular hn y x, fun _ _ e => h.card e.ne, fun _ _ e _ => h.card e⟩
  obtain ⟨hnv, heq⟩ := friendshipParameters hd hs
  exact hn x ((G.degree_eq_card_sub_one x).mp (by omega))

theorem emptyFriendship : Friendship (⊥ : SimpleGraph (Fin 0)) ∧
    ¬ ∃ x, (⊥ : SimpleGraph (Fin 0)).IsUniversal x :=
  ⟨fun x => Fin.elim0 x, fun ⟨x, _⟩ => Fin.elim0 x⟩

end Spectral
end StructuralGraphsAndMatroidFlow
