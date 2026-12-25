import TwistCompatibility.Genus2.Minors.Pencils

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap
variable {ι κ τ K L : Type} [Field K] [Field L] [Fintype τ] [Fintype ι]
variable [Fintype κ] {r : κ → ℕ}
    [CharP K 2] [CharP L 2]

/-- A reduced subspace with the same defining equations after extending
scalars. The independent horizontal basis remains independent. -/
def extension (f : K →+* L) (R Q : Matrix τ ι K) :=
  presented (R.map f) ((Rᵀ * Q).map f)

variable {W : Submodule K ((Sites r → K) × (Sites r → K))} {R Q : Matrix (Sites r) ι K}

omit [CharP L 2] in
theorem identity_extension (hw : SelfDual W) (h : Lifts W R Q) :
    extension (RingHom.id K) R Q = W := present_eq hw h

theorem extension_selfDual (f : K →+* L) (hw : SelfDual W) (h : Lifts W R Q) :
    SelfDual (extension f R Q) := by
  apply selfDual_presented (map_independent f h.independent)
  rw [← transpose_map,hw.symmetry h]

variable [DecidableEq κ] [DecidableEq ι]

/-- For a single reduced space, the full set of genuine projective
slopes over L and the binary axes over K have equal minima. -/
theorem descent (f : K →+* L) (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (hw : SelfDual W) (h : Lifts W R Q) :
    let μ := c + Fintype.card ι - (universal (Rᵀ * Q) (components R)).rank
    IsLeast (Set.range fun I =>
      c + finrank K (W ⊓ axes (extract K r I) : Submodule K _)) μ ∧
    IsLeast (Set.range fun z =>
      c + finrank L (extension f R Q ⊓ pencil r z : Submodule L _)) μ := by
  dsimp only
  constructor
  · simp_rw [coordinates hw h _ (extract_injective _), extract_mul]
    exact branch_minimum c hr _ (hw.symmetry h) (components R)
  have hs : ((Rᵀ * Q).map f)ᵀ = (Rᵀ * Q).map f := by rw [← transpose_map,hw.symmetry h]
  have hm := extension_min hr f _ (hw.symmetry h) (components R)
  unfold extension
  simp_rw [pencil_coordinates (map_independent f h.independent) _ hs]
  have ha := rank_nullity (universal (Rᵀ * Q) (components R))
  rw [show c + Fintype.card ι - (universal (Rᵀ * Q) (components R)).rank =
      c + nullity (universal (Rᵀ * Q) (components R)) by omega]
  obtain ⟨⟨z,hz⟩,hl⟩ := hm
  refine ⟨⟨z,congrArg (c + ·) hz⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact Nat.add_le_add_left (hl (Set.mem_range_self w)) _

/-- In these coordinates the quadratic refinement is x dot y.
Its vanishing on W suffices for the exact one-dimensional test. -/
theorem reduced_reach_one (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (hw : SelfDual W) (h : Lifts W R Q) (hq : ∀ x y, (x,y) ∈ W → x ⬝ᵥ y = 0) :
    let μ := c + Fintype.card ι - (universal (Rᵀ * Q) (components R)).rank
    (∃ I, c + finrank K (W ⊓ axes (extract K r I) : Submodule K _) = 1) ↔
    μ = 1 ∨ (μ = 0 ∧ ∃ i, r i = 1) := by
  simp_rw [coordinates hw h _ (extract_injective _), extract_mul]
  exact reach_one c hr _ (hw.symmetry h) (h.alternating hq) (components R)

theorem reduced_reach_zero (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (hw : SelfDual W) (h : Lifts W R Q) :
    (∃ I, c + finrank K (W ⊓ axes (extract K r I) : Submodule K _) = 0) ↔
    c + Fintype.card ι - (universal (Rᵀ * Q) (components R)).rank = 0 := by
  simp_rw [coordinates hw h _ (extract_injective _), extract_mul]
  exact reach_zero c hr _ (hw.symmetry h) (components R)

end TwistCompatibility.Genus2.Minors
