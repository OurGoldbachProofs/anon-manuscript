import TwistCompatibility.Elliptic.Boundary.Augment

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary
open TwistCompatibility.Upstream.Graph (Data)

local instance decLinear (s : Codes) (l : Pair) (a b : F) : Decidable (linearTest s l a b) := by
  unfold linearTest
  infer_instance

local instance decAug (s : Codes) (d : Bool) (u : F) : Decidable (augmentedTest s d u) := by
  unfold augmentedTest
  infer_instance

/-- The three unaugmented families choose a line and two scalar updates.
The last two tests allow either endpoint of an added site. -/
theorem classify_first :
    ∀ T ∈ firstTests.map (fun t => t.map (fun s => s.erase 0)),
      (∃ s ∈ T, ∃ l α β, linearTest s l α β) ∨
      (∃ d, ∀ u, ∃ s ∈ T, augmentedTest s d u) := by
  decide +kernel

variable {k : ℕ} (D : Data F k) (f : Fin k → F) (T : Profile)

theorem avoidFirst (h : T ∈ firstTests.map (fun t => t.map (fun s => s.erase 0))) :
    Witness D f T := by
  rcases classify_first _ h with ⟨s,hs,l,α,β,ht⟩ | ⟨d,ht⟩
  · exact avoidLinear D f T s hs l α β ht
  · exact avoidAugmented D f T d ht

/-- The assignment may depend on the test. This quantifier order is
essential for the covering argument. -/
theorem avoidFull (h : T ∈ fullTests) : Witness D f T := by
  rcases List.mem_append.mp h with h | h
  · exact avoidFirst D f T h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  exact avoidPlane D f _ hs

end TwistCompatibility.Elliptic.Boundary
