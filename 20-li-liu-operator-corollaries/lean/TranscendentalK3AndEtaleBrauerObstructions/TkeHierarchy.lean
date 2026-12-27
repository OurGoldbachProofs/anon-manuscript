import TranscendentalK3AndEtaleBrauerObstructions.TkeTwist
import TranscendentalK3AndEtaleBrauerObstructions.TkeFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Comparison

theorem constantSum (f : Profile) : total (globalTrace f) = 0 := by
  unfold globalTrace total
  rw [Finsupp.sum_sub_index (by intros; rfl),Finsupp.sum_single_index (by rfl),sub_self]

variable {X B Y T : Type} [AddCommGroup T]

def orthogonal (eval : B → X → Profile) : Set X := {x | ∀ b, total (eval b x) = 0}

def survives {F : Type} (G : Lefschetz F X) : Set X :=
  {x | ∀ t, ∃ d, ∃ y : G.Lift t d, G.map t d y = x ∧ y ∈ orthogonal (G.eval t d)}

theorem liftAll {F : Type} (G : Lefschetz F X) (z : F) :
    G.inclusion z ∈ survives G := by
  intro t
  obtain ⟨d,b⟩ := G.twistAtPoint t
  refine ⟨d,G.fibreProduct t d b z,G.cartesian t d b z,?_⟩
  intro c
  rw [G.compare,constantSum]

end Comparison

namespace Bielliptic
open Comparison
variable {X B Y T : Type} [AddCommGroup T]
    (G : BiellipticData X B Y T everywhereTwist (curve (1:ℚ)))

def doubleCoverTest : Set X :=
  {x | ∃ d, ∃ z : G.cover d, G.projection d z = x ∧ z ∈ orthogonal (G.evaluate d)}

theorem survivesBrauer (y : Y) : G.project y ∈ orthogonal G.eval := by
  intro b
  rw [G.pull,constantSum]

theorem detected (empty : ¬curve (1:ℚ)) : doubleCoverTest G = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨d,z,_,hz⟩
  have e := unique (G.forget d z)
  subst d
  apply empty
  apply G.neutral.mp
  apply G.dual
  intro s
  rw [← G.cassels s z]
  exact hz _

theorem strict (rankInput : ∀ a b : ℚ, b^2 ≠ a^3-1221)
    (etale : Set X) (test : etale ⊆ doubleCoverTest G) (lift : Y) :
    ¬patch ℚ ∧ etale = ∅ ∧ etale ⊂ orthogonal G.eval := by
  obtain ⟨a,b⟩ := noRational rankInput
  rw [detected G b] at test
  have e := Set.eq_empty_of_subset_empty test
  refine ⟨a,e,?_⟩
  rw [e]
  exact Set.empty_ssubset.mpr ⟨_,survivesBrauer G lift⟩

end Bielliptic

namespace Family
open Comparison Surface

structure Representative (M : ℕ) (K : Type) [Field K] where
  u : K
  v : K
  x : K
  y : K
  z : K
  equations : Equations (mode M) (M:K) 1 0 u v x y z
  nonzero : Nonzero u v x y z

structure Adeles (M : ℕ) where
  realPoint : Representative M ℝ
  finitePoint : ∀ p : ℕ, ∀ [Fact p.Prime], Representative M ℚ_[p]

theorem choosePoint {K : Type} [Field K] {M : ℕ} (s : Fibre (mode M) (M:K) 1 0) :
    Nonempty (Representative M K) := by
  obtain ⟨u,v,x,y,z,e,n⟩ := s
  exact ⟨⟨u,v,x,y,z,e,n⟩⟩

noncomputable def overInfinity {L : List ℕ} (f : Factors L) : Adeles L.prod where
  realPoint := Classical.choice (choosePoint (fibrePoint f (real_place L.prod)))
  finitePoint p _ := Classical.choice (choosePoint (fibrePoint f (padic_place f p)))

theorem separation {X : Type} {L : List ℕ} (f : Factors L) (n : L.Nodup)
    (o : Odd L.length) (G : Lefschetz (Adeles L.prod) X) :
    ¬Total L.prod ℚ ∧ G.inclusion (overInfinity f) ∈ survives G ∧
    ¬∃ a, AdelicInvariants L.prod a ∧
      ((∑ p ∈ L.toFinset, a p : ℚ) : AddCircle (1:ℚ)) = 0 :=
  ⟨fun h => Nat.not_even_iff_odd.mpr o ((parity f n).mp h),liftAll G _,(brauer_manin f n o).2⟩

end Family
end TranscendentalK3AndEtaleBrauerObstructions
