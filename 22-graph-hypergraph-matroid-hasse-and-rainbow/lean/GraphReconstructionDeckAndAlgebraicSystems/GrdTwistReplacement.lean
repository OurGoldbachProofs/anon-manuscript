import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgePacking
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeMass
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- For an even number of missing edges the positive term in the signed
-- intersection identity forces a relabelling of the original graph itself.
theorem twistEvenOverlap {G H : SimpleGraph V} (hd : SameEDeck G H)
    (hn : ¬ Nonempty (G ≃g H)) (D : EdgeFamily V) (hs : D ⊆ edgeFamily G)
    (he : Even D.card) :
    ∃ p : Equiv.Perm V, edgeMove p (edgeFamily G) ∩ edgeFamily G = edgeFamily G \ D := by
  by_contra! h
  have hp := edgeParity hd hn (show edgeFamily G \ D ⊆ edgeFamily G from Finset.sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self hs, he.neg_one_pow, one_mul, edgeSlices_zero h] at hp
  have ha := edgeAutCount_pos (edgeFamily G)
  have hz := edgeSlices_nonneg (edgeFamily H) (edgeFamily G) (edgeFamily G \ D)
  omega

theorem twistReplacement {G H : SimpleGraph V} (hd : SameEDeck G H)
    (hn : ¬ Nonempty (G ≃g H)) (D : EdgeFamily V) (hs : D ⊆ edgeFamily G)
    (he : Even D.card) :
    ∃ R ⊆ edgeFamily (⊤ : SimpleGraph V) \ edgeFamily G,
      R.card = D.card ∧ ∃ p : Equiv.Perm V,
        (edgeFamily G \ D) ∪ R = edgeMove p (edgeFamily G) := by
  obtain ⟨p,hp⟩ := twistEvenOverlap hd hn D hs he
  refine ⟨edgeMove p (edgeFamily G) \ edgeFamily G, ?_, ?_, p, ?_⟩
  · intro e he'
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp he'
    exact Finset.mem_sdiff.mpr ⟨edgeMove_sub_top G p ha,hb⟩
  · have hc := Finset.card_sdiff_add_card_inter (edgeMove p (edgeFamily G)) (edgeFamily G)
    rw [hp, edgeMove_size, Finset.card_sdiff_of_subset hs] at hc
    have := Finset.card_le_card hs
    omega
  · rw [← hp, Finset.union_comm, Finset.sdiff_union_inter]

theorem twistNoReplacement (G : SimpleGraph V) (D : EdgeFamily V)
    (hs : D ⊆ edgeFamily G) (he : Even D.card)
    (h : ∀ R ⊆ edgeFamily (⊤ : SimpleGraph V) \ edgeFamily G,
      R.card = D.card → ∀ p : Equiv.Perm V,
        (edgeFamily G \ D) ∪ R ≠ edgeMove p (edgeFamily G)) :
    EdgeReconstructible G := by
  intro H hd
  by_contra hn
  obtain ⟨R,hr,hc,p,hp⟩ := twistReplacement hd hn D hs he
  exact h R hr hc p hp

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- This is six times the ordinary triangle count on a simple graph.
def twistOrderedTriangles (A : EdgeFamily V) : ℕ :=
  ∑ x : V, ∑ y : V, ∑ z : V,
    if s(x,y) ∈ A ∧ s(y,z) ∈ A ∧ s(z,x) ∈ A then 1 else 0

theorem twistOrderedTrianglesMove (p : Equiv.Perm V) (A : EdgeFamily V) :
    twistOrderedTriangles (edgeMove p A) = twistOrderedTriangles A := by
  have h (x y : V) : s(p x,p y) ∈ edgeMove p A ↔ s(x,y) ∈ A := edgeMove_mem p A s(x,y)
  unfold twistOrderedTriangles
  rw [← Equiv.sum_comp p]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp p]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp p]
  simp only [h]

-- Every pair of old edges must be replaceable by two genuine nonedges
-- with unchanged degree multiplicities and unchanged triangle count.
theorem twistProfileTriangles (G : SimpleGraph V) (D : EdgeFamily V)
    (hs : D ⊆ edgeFamily G) (hc : D.card = 2)
    (h : ∀ R ⊆ edgeFamily (⊤ : SimpleGraph V) \ edgeFamily G,
      R.card = 2 → edgeProfile ((edgeFamily G \ D) ∪ R) = edgeProfile (edgeFamily G) →
        twistOrderedTriangles ((edgeFamily G \ D) ∪ R) ≠ twistOrderedTriangles (edgeFamily G)) :
    EdgeReconstructible G := by
  apply twistNoReplacement G D hs (by rw [hc]; exact ⟨1, rfl⟩)
  intro R hr hh p hp
  apply h R hr (hh.trans hc)
  · rw [hp]
    exact funext (edgeProfile_move p _)
  · rw [hp, twistOrderedTrianglesMove]

theorem twistProfileOnly (G : SimpleGraph V) (D : EdgeFamily V)
    (hs : D ⊆ edgeFamily G) (hc : D.card = 2)
    (h : ∀ R ⊆ edgeFamily (⊤ : SimpleGraph V) \ edgeFamily G,
      R.card = 2 → edgeProfile ((edgeFamily G \ D) ∪ R) ≠ edgeProfile (edgeFamily G)) :
    EdgeReconstructible G := by
  exact twistProfileTriangles G D hs hc (fun R hr he eq => (h R hr he eq).elim)

end GraphReconstructionDeckAndAlgebraicSystems
