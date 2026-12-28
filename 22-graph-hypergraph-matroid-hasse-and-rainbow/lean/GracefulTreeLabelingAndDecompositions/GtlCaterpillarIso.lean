import GracefulTreeLabelingAndDecompositions.GtlRelabel
import GracefulTreeLabelingAndDecompositions.GtlCaterpillar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def Caterpillar (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (W : Type) (H : SimpleGraph W) (a : W), Spine H a m ∧ Nonempty (G ≃g H)

theorem caterpillar_alpha (s : Caterpillar G m) : Alpha G m := by
  obtain ⟨_,_,_,a,⟨e⟩⟩ := s
  obtain ⟨_,_,h,_⟩ := spine_alpha a
  exact ⟨_,_,pull_alpha e h⟩

theorem caterpillar_graceful (s : Caterpillar G m) : Graceful G m :=
  (caterpillar_alpha s).graceful

theorem spine_end_extension [Fintype V] {v : V} (s : Spine G v m) :
    Caterpillar (addLeaf G v) (m+1) :=
  ⟨_,_,_,s.advance,⟨SimpleGraph.Iso.refl⟩⟩

end GracefulTreeLabelingAndDecompositions
