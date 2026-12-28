import GraphReconstructionDeckAndAlgebraicSystems.GrdExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem separatedCard (hn : 3 ≤ Fintype.card V) (v : V)
    (hs : ∀ a b, G.Adj a v → valence G a ≠ valence G b + 1) :
    VertexReconstructible G := by
  classical
  intro H h
  obtain ⟨q, hq⟩ := h
  obtain ⟨p, _, pe⟩ := hq v
  have inc (a : V) (ha : G.Adj a v) : H.Adj (p a) (p v) := by
    obtain ⟨b, hb⟩ := q.surjective (p a)
    have t := deletedDegree hn ⟨q, hq⟩ (hq b)
    rw [hb] at t
    have m := valence_restore G v a
    rw [residual_paired p v a ha.ne pe, (link_one _ _ _).mpr ha] at m
    have u := valence_restore H (p v) (p a)
    have y := link_le_one H (p a) (p v)
    have := hs a b ha
    rw [← link_one]
    omega
  refine fullFromInclusion p (sameMass hn ⟨q, hq⟩) ?_
  intro a b e
  by_cases ha : a = v
  · subst a
    exact (inc b e.symm).symm
  by_cases hb : b = v
  · subst b
    exact inc a e
  exact (pe a b ha hb).mp e

theorem separatedDegrees (hn : 3 ≤ Fintype.card V)
    (hs : ∀ a b, valence G a ≠ valence G b + 1) : VertexReconstructible G := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact separatedCard hn v fun a b _ => hs a b

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem regularReconstruction (hn : 3 ≤ Fintype.card V) [DecidableRel G.Adj]
    {d : ℕ} (hr : G.IsRegularOfDegree d) : VertexReconstructible G := by
  apply separatedDegrees hn
  intro a b
  rw [valence_degree, valence_degree, hr.degree_eq a, hr.degree_eq b]
  omega

theorem bidegreeReconstruction (hn : 3 ≤ Fintype.card V) {d e : ℕ} (gap : d + 2 ≤ e)
    (h : ∀ v, valence G v = d ∨ valence G v = e) : VertexReconstructible G := by
  apply separatedDegrees hn
  intro a b
  have := h a
  have := h b
  omega

theorem isolatedReconstruction (hn : 3 ≤ Fintype.card V) (v : V)
    (h : ∀ a, ¬G.Adj v a) : VertexReconstructible G :=
  separatedCard hn v fun a _ e => (h a e.symm).elim

end GraphReconstructionDeckAndAlgebraicSystems
