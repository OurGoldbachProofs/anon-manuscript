import TwistCompatibility.Elliptic.Application
import TwistCompatibility.Elliptic.Instances.Masks
import TwistCompatibility.Elliptic.Instances.Trial
import TwistCompatibility.Elliptic.Boundary.EqLocus

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Module

/-- The letters counting curves in the simultaneous assertion are independent
of the number of lower rows in the fixed-output estimate. -/
theorem three_labels (E G H : Normalized.Curve) :
    1 ≤ (E.labels ∩ G.labels ∩ H.labels).card :=
  Finset.card_pos.mpr (three_curves E.large G.large H.large)

namespace Sharp
open Descent

def joint (cs : List Curve) :=
  (cs.map allowedLabels).foldr (· ∩ ·) Finset.univ

theorem joint_iff (cs : List Curve) (l : Label) :
    l ∈ joint cs ↔ ∀ c ∈ cs, possible c l.val := by
  induction cs with
  | nil => simp [joint]
  | cons c cs ih =>
    unfold joint at *
    simp [allowed_iff,ih]

/-- All four old supports are disjoint. Among the four triples, two have
exactly one simultaneous label, so the uniform lower bound cannot be raised. -/
theorem exact_intersections :
    examples.Pairwise (fun c d => Disjoint c.ps.toFinset d.ps.toFinset) ∧
    joint examples = ∅ ∧
    (List.range 4).map (fun i => joint (examples.eraseIdx i)) =
      [({3} : Finset Label),{4},{2,5},{1,6}] := by
  refine ⟨by decide,?_,?_⟩
  · rw [joint,exact_masks]
    decide
  · simp only [joint,← List.eraseIdx_map,exact_masks]
    decide

theorem single_label :
    ∃! l : Label, ∀ c ∈ examples.eraseIdx 0, possible c l.val := by
  have h : joint (examples.eraseIdx 0) = {3} := by
    exact Option.some.inj (congrArg List.head? exact_intersections.2.2)
  simp only [← joint_iff,h,Finset.mem_singleton]
  exact ⟨3,rfl,fun _ h => h⟩

/-- The actual old-place kernels allow every triple but not all four,
even after including the two unit equations at the new prime. -/
theorem prime_certificate :
    (∀ i < 4, ∃ d : ℤ, d.natAbs.Prime ∧ (∀ c ∈ examples, unitInput c d) ∧
      ∀ c ∈ examples.eraseIdx i, finrank F (newKernel c d) ≤ 1) ∧
    ¬ (∃ d : ℤ, d.natAbs.Prime ∧ (∀ c ∈ examples, unitInput c d) ∧
      ∀ c ∈ examples, finrank F (newKernel c d) ≤ 1) := by
  refine ⟨triples_realized,?_⟩
  rintro ⟨d,_,hd,h⟩
  exact no_four_new hd h

end Sharp
end TwistCompatibility.Elliptic.Boundary.EqNine
