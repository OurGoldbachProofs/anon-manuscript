import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistComponents
import Mathlib.Algebra.MvPolynomial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V E : Type}

-- Evaluate the ordinary rank-nullity expansion of the graphic Tutte polynomial.
noncomputable def twistEval {R : Type} [CommRing R] (g : E → V × V) (s : Finset E)
    (x y : R) : R :=
  ∑ a ∈ s.powerset, (x - 1) ^ (twistRank g s - twistRank g a) *
    (y - 1) ^ (a.card - twistRank g a)

noncomputable def twistTutte (g : E → V × V) (s : Finset E) : MvPolynomial (Fin 2) ℤ :=
  twistEval g s (MvPolynomial.X 0) (MvPolynomial.X 1)

def twistSetEmbedding (q : Equiv.Perm E) : Finset E ↪ Finset E :=
  ⟨Finset.map q.toEmbedding, Finset.map_injective _⟩

theorem twistMapPower (q : Equiv.Perm E) (s : Finset E) :
    s.powerset.map (twistSetEmbedding q) = (s.map q.toEmbedding).powerset := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp ha))
  · simp

theorem twistEvalTransport {R : Type} [CommRing R] (g h : E → V × V)
    (q : Equiv.Perm E) (s : Finset E) (x y : R)
    (hr : ∀ a ⊆ s, twistRank g a = twistRank h (a.map q.toEmbedding)) :
    twistEval g s x y = twistEval h (s.map q.toEmbedding) x y := by
  rw [twistEval, twistEval, ← twistMapPower, Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro a ha
  simp only [twistSetEmbedding, Function.Embedding.coeFn_mk, Finset.card_map,
    hr a (Finset.mem_powerset.mp ha), hr s (Finset.Subset.refl s)]

theorem twistTutteTransport [Finite V] (g h : E → V × V)
    (q : Equiv.Perm E) (s : Finset E) (p : Equiv.Perm (V → Bool))
    (hp : ∀ f e, e ∈ s → (f (g e).1 = f (g e).2 ↔ p f (h (q e)).1 = p f (h (q e)).2)) :
    twistTutte g s = twistTutte h (s.map q.toEmbedding) := by
  apply twistEvalTransport
  intro a ha
  apply twistRankOfColors _ _ _ _ p
  intro f
  constructor
  · intro hf j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hj
    exact (hp f e (ha he)).mp (hf e he)
  · intro hf e he
    exact (hp f e (ha he)).mpr (hf (q e) (Finset.mem_map.mpr ⟨e, he, rfl⟩))

end GraphReconstructionDeckAndAlgebraicSystems
