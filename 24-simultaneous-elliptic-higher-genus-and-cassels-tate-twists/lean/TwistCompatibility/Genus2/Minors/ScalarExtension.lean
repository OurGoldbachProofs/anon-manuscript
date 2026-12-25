import TwistCompatibility.Genus2.Minors.Descent

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix Module Submodule LinearMap
variable {ι κ τ K L : Type} [Field K] [Field L] [Fintype τ] [Fintype ι]

def extendedSpace (f : K →+* L) (W : Submodule K ((τ → K) × (τ → K))) :=
  span L (Set.range fun p : W => (f ∘ p.val.1,f ∘ p.val.2))

omit [Fintype τ] in
theorem span_columns (f : K →+* L) (W : Submodule K ((τ → K) × (τ → K)))
    (R Q : Matrix τ ι K) (h : ∀ i, (R.col i,Q.col i) ∈ W) (x : ι → L) :
    (R.map f *ᵥ x,Q.map f *ᵥ x) ∈ extendedSpace f W := by
  have he : (R.map f *ᵥ x,Q.map f *ᵥ x) =
      ∑ i, x i • ((R.map f).col i,(Q.map f).col i) := by
    ext j <;> simp [mulVec,dotProduct,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (subset_span ⟨⟨_,h i⟩,rfl⟩)

variable [CharP K 2] [CharP L 2]
variable {W : Submodule K ((τ → K) × (τ → K))} {R Q : Matrix τ ι K}

omit [CharP L 2] in
theorem vertical_generators (f : K →+* L) (hw : SelfDual W) (h : Lifts W R Q)
    (w : τ → L) (hz : (R.map f)ᵀ *ᵥ w = 0) : (0,w) ∈ extendedSpace f W := by
  classical
  obtain ⟨S,hs⟩ := leftInverse h.independent
  let P := (1 : Matrix τ τ K) + Sᵀ * Rᵀ
  have hp : Rᵀ * P = 0 := by
    unfold P
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← transpose_mul,hs,transpose_one,
      Matrix.one_mul]
    ext; exact CharTwo.add_self_eq_zero _
  have hw' (i : τ) : ((0 : Matrix τ τ K).col i,P.col i) ∈ W := by
    change (0,P.col i) ∈ W
    rw [hw.vertical_iff h, ← mulVec_single_one, mulVec_mulVec,hp,zero_mulVec]
  have hu : P.map f *ᵥ w = w := by
    rw [show P = _ from rfl, Matrix.map_add _ (map_add f), Matrix.map_mul, transpose_map,transpose_map,
      Matrix.map_one f (map_zero f) (map_one f), add_mulVec,one_mulVec,← mulVec_mulVec,hz,
      mulVec_zero,add_zero]
  have hl := span_columns f W _ _ hw' w
  rwa [Matrix.map_zero f (map_zero f),zero_mulVec,hu] at hl

/-- Solving the same equations over an extension field gives exactly the
linear span of the embedded solutions over the original field. -/
theorem extension_span (f : K →+* L) (hw : SelfDual W) (h : Lifts W R Q) :
    extension f R Q = extendedSpace f W := by
  apply le_antisymm
  · rintro ⟨x,y⟩ ⟨u,hx,hy⟩
    change R.map f *ᵥ u = x at hx
    change (Rᵀ * Q).map f *ᵥ u + (R.map f)ᵀ *ᵥ y = 0 at hy
    subst x
    have hw' : (R.map f)ᵀ *ᵥ (Q.map f *ᵥ u + y) = 0 := by
      rw [mulVec_add,mulVec_mulVec,← transpose_map,← Matrix.map_mul]
      exact hy
    have hv := vertical_generators f hw h _ hw'
    have he := (extendedSpace f W).add_mem (span_columns f W _ _ h.lift u) hv
    rw [Prod.mk_add_mk, add_zero,← add_assoc,
      show Q.map f *ᵥ u + Q.map f *ᵥ u = 0 by ext; exact CharTwo.add_self_eq_zero _,zero_add] at he
    exact he
  apply span_le.mpr
  rintro _ ⟨⟨⟨x,y⟩,hxy⟩,rfl⟩
  obtain ⟨u,rfl⟩ := h.projects hxy
  have hu := (hw.member_iff h _ _).mp hxy
  refine ⟨f ∘ u,funext fun j => (f.map_mulVec _ _ j).symm,?_⟩
  ext j
  change (((Rᵀ * Q).map f) *ᵥ (f ∘ u) + (R.map f)ᵀ *ᵥ (f ∘ y)) j = 0
  rw [Pi.add_apply, ← transpose_map,← f.map_mulVec,← f.map_mulVec,← map_add,
    ← Pi.add_apply,hu,Pi.zero_apply,map_zero]

variable [Fintype κ] [DecidableEq κ] {r : κ → ℕ}

/-- The exact minimum and its finite bordered-minor criterion together,
for the actual binary axes and the entire projective pencil over L. -/
theorem exact_minimum (f : K →+* L) (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (W : Submodule K ((Sites r → K) × (Sites r → K))) (hw : SelfDual W) :
    ∃ R Q : Matrix (Sites r) (Fin (finrank K (domain W))) K, Lifts W R Q ∧
      let m := (universal (Rᵀ * Q) (components R)).rank
      let μ := c + finrank K (domain W) - m
      IsGreatest (orders (Rᵀ * Q) (components R)) m ∧
      IsLeast (Set.range fun I =>
        c + finrank K (W ⊓ axes (extract K r I) : Submodule K _)) μ ∧
      IsLeast (Set.range fun z =>
        c + finrank L (extendedSpace f W ⊓ pencil r z : Submodule L _)) μ := by
  obtain ⟨R,Q,h⟩ := chooseLifts W
  refine ⟨R,Q,h,borderedRank hr _ (hw.symmetry h) _,?_⟩
  have hd := descent f c hr hw h
  rw [Fintype.card_fin,extension_span f hw h] at hd
  exact hd

end TwistCompatibility.Genus2.Minors
