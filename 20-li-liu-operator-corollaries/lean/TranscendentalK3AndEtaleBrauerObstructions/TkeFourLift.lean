import TranscendentalK3AndEtaleBrauerObstructions.TkeFourBase
import TranscendentalK3AndEtaleBrauerObstructions.TkeFourProjection
import TranscendentalK3AndEtaleBrauerObstructions.TkeSectionLift
import TranscendentalK3AndEtaleBrauerObstructions.TkeHierarchy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Bielliptic.Four
open Comparison

theorem toCurve {K : Type} [Field K] [CharZero K] (v : Point K) : curve (1:K) := by
  obtain ⟨a,b,c,d,e,f,n⟩ := v
  exact ⟨-lo a b c d,hi a b c d,243*norm a b c d,basePointFree a b c d e f n,
    (one_mul _).trans (projectionEquation a b c d e f)⟩

structure Adeles where
  realPoint : Point ℝ
  finitePoint : ∀ p : ℕ, ∀ [Fact p.Prime], Point ℚ_[p]

noncomputable def witness (h : GoodSections quart slope) : Adeles where
  realPoint := Classical.choice realLift
  finitePoint p _ := Classical.choice (finiteLift (seeds h p Fact.out))

theorem image (z : Adeles) : patch ℝ ∧ ∀ p : ℕ, ∀ [Fact p.Prime], patch ℚ_[p] :=
  ⟨sectionAtInfinity (toCurve z.realPoint),fun p _ => sectionAtInfinity (toCurve (z.finitePoint p))⟩

theorem separation {X B T : Type} [AddCommGroup T]
    (G : BiellipticData X B Adeles T everywhereTwist (curve (1:ℚ)))
    (finiteField : GoodSections quart slope) (rankInput : ∀ a b : ℚ, b^2 ≠ a^3-1221)
    (etale : Set X) (test : etale ⊆ doubleCoverTest G) :
    ¬patch ℚ ∧ etale = ∅ ∧ etale ⊂ orthogonal G.eval ∧
      G.project (witness finiteField) ∈ orthogonal G.eval := by
  obtain ⟨a,b,c⟩ := strict G rankInput etale test (witness finiteField)
  exact ⟨a,b,c,survivesBrauer G _⟩

end Bielliptic.Four
end TranscendentalK3AndEtaleBrauerObstructions
