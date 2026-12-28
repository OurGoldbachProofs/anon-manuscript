import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgMatchDeletion
import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgGraphPoly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V W : Type}

theorem algMatchingCongr (G : SimpleGraph V) (H : SimpleGraph W) (p : V ≃ W)
    (hp : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y)) (s : Equiv.Perm V) :
    AlgMatching G s ↔ AlgMatching H (p.permCongr s) := by
  unfold AlgMatching Function.Involutive
  conv_rhs =>
    rw [← Equiv.forall_congr_right p, ← Equiv.forall_congr_right p]
  simp [Equiv.permCongr_apply, hp]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem algSupportCongr (p : V ≃ W) (s : Equiv.Perm V) :
    (p.permCongr s).support = s.support.map p.toEmbedding := by
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  have he : p x ∈ s.support.map p.toEmbedding ↔ x ∈ s.support := Finset.mem_map' _
  rw [he]
  simp [Equiv.permCongr_apply]

theorem algMatchingPolyCongr (G : SimpleGraph V) (H : SimpleGraph W) (p : V ≃ W)
    (hp : ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y)) :
    algMatchingPolynomial G = algMatchingPolynomial H := by
  unfold algMatchingPolynomial
  refine Finset.sum_bij (fun s _ => p.permCongr s) ?_ ?_ ?_ ?_
  · intro s hs
    rwa [algMemMatchings, ← algMatchingCongr G H p hp, ← algMemMatchings]
  · exact fun _ _ _ _ h => p.permCongr.injective h
  · intro t ht
    obtain ⟨s,rfl⟩ := p.permCongr.surjective t
    rw [algMemMatchings, ← algMatchingCongr G H p hp, ← algMemMatchings] at ht
    exact ⟨s,ht,rfl⟩
  · intro s _
    rw [algSupportCongr, Finset.card_map, Fintype.card_congr p]

theorem algMatchingDeckDerivative {G H : SimpleGraph V} (h : SameVDeck G H) :
    Polynomial.derivative (algMatchingPolynomial G) =
      Polynomial.derivative (algMatchingPolynomial H) := by
  obtain ⟨q,hq⟩ := h
  rw [algMatchingDerivative, algMatchingDerivative]
  refine Fintype.sum_equiv q _ _ ?_
  intro v
  obtain ⟨p,hp,e⟩ := hq v
  rw [← hp]
  let w : {x // x ≠ v} ≃ {x // x ≠ p v} :=
    Equiv.subtypeEquiv p (fun x => (not_congr p.injective.eq_iff).symm)
  exact algMatchingPolyCongr _ _ w fun x y => e _ _ x.property y.property

theorem algMatchingDeckCoeff {G H : SimpleGraph V} (h : SameVDeck G H) (k : ℕ) :
    (algMatchingPolynomial G).coeff (k+1) = (algMatchingPolynomial H).coeff (k+1) :=
  algPositiveCoefficients (algMatchingDeckDerivative h) k

end GraphReconstructionDeckAndAlgebraicSystems
