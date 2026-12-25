import AlgebraicLifting.Intersection.EdgeFormula

/-! # Exposed segments

The supporting line cuts the entire convex hull in the chord joining
the extreme maximizing generators. This excludes spurious subdivisions
caused by redundant lattice points on a face. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

def exposed (P : Polygon) (n : ℤ × ℤ) :=
  {z ∈ P.body | pairing n z = P.h n}

def upperFace (P : Polygon) (s : ℝ) :=
  {z ∈ P.body | z.2 - s*z.1 = P.support s}

theorem upperFace_convex (P : Polygon) (s : ℝ) : Convex ℝ (P.upperFace s) := by
  let L := LinearMap.snd ℝ ℝ ℝ - s • LinearMap.fst ℝ ℝ ℝ
  exact (Pick.convex_hull _).inter (convex_hyperplane L.isLinear (P.support s))

theorem upperFace_subset (P : Polygon) (s : ℝ) {C : Set (ℝ × ℝ)}
    (hc : Convex ℝ C)
    (hm : ∀ p ∈ P.pts, score s p = P.support s → Pick.embed p ∈ C) :
    P.upperFace s ⊆ C := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - s • LinearMap.fst ℝ ℝ ℝ
  have hsub : P.body ⊆ {p ∈ P.body | L p = P.support s → p ∈ C} := by
    apply convexHull_min
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨Pick.mem_hull hp, hm p hp⟩
    rintro p ⟨hp,he⟩ q ⟨hq,hf⟩ a b ha hb hab
    refine ⟨Pick.convex_hull P.pts hp hq ha hb hab, ?_⟩
    rcases ha.eq_or_lt with h|h
    · subst a
      rw [zero_add] at hab
      subst b
      simpa only [zero_smul, one_smul, zero_add] using hf
    rcases hb.eq_or_lt with k|k
    · subst b
      rw [add_zero] at hab
      subst a
      simpa only [zero_smul, one_smul, add_zero] using he
    intro heq
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
    have hl : L p ≤ P.support s := P.supporting s hp
    have hr : L q ≤ P.support s := P.supporting s hq
    have hm' : (a+b)*P.support s = P.support s := by rw [hab,one_mul]
    apply hc _ _ ha hb hab
    · apply he
      exact le_antisymm hl ((mul_le_mul_iff_right₀ h).mp
        (by linarith only [heq,hm',mul_le_mul_of_nonneg_left hr hb]))
    · apply hf
      exact le_antisymm hr ((mul_le_mul_iff_right₀ k).mp
        (by linarith only [heq,hm',mul_le_mul_of_nonneg_left hl ha]))
  exact fun _ hz => (hsub hz.1).2 hz.2

theorem upperFace_eq (P : Polygon) (s : ℝ) :
    P.upperFace s = segment ℝ (Pick.embed (P.left s)) (Pick.embed (P.right s)) := by
  apply Subset.antisymm _ ((P.upperFace_convex s).segment_subset
    ⟨Pick.mem_hull (P.left_mem s),rfl⟩ ⟨Pick.mem_hull (P.right_mem s),P.score_right s⟩)
  apply P.upperFace_subset s (convex_segment _ _)
  intro p hp he
  have eq (q : ℤ × ℤ) (h : score s q = P.support s) :
      ((q.1 : ℝ),s*q.1 + P.support s) = Pick.embed q := by
    rw [← h, score, add_sub_cancel, Pick.embed]
  rw [← eq p he]
  apply Pick.chord_mem (convex_segment _ _)
    (a := (P.left s).1) (b := (P.right s).1)
  · rw [eq _ rfl]; exact left_mem_segment _ _ _
  · rw [eq _ (P.score_right s)]; exact right_mem_segment _ _ _
  exact ⟨Int.cast_le.mpr (P.left_le s hp he),Int.cast_le.mpr (P.le_right s hp he)⟩

theorem exposed_top (P : Polygon) {s : ℝ} (hx : 0 < P.dx s) :
    P.exposed (-P.stepY s,P.stepX s) = P.upperFace s := by
  ext z
  have hp : (P.stepX s : ℝ) ≠ 0 := by exact_mod_cast (P.stepX_pos hx).ne'
  simp only [exposed, upperFace, mem_ofPred_eq, P.h_top P hx, pairing, Int.cast_neg, P.stepY_eq hx]
  rw [show -(s*P.stepX s)*z.1 + P.stepX s*z.2 = P.stepX s*(z.2-s*z.1) by ring,
    mul_right_inj' hp]

theorem exposed_flip (P : Polygon) (a b : ℤ) :
    P.exposed (a,-b) = Pick.mirror '' P.flip.exposed (a,b) := by
  ext ⟨x,y⟩
  rw [Pick.mem_mirror]
  simp only [exposed, mem_ofPred_eq, h_flip, body_flip, Pick.mem_mirror]
  simp [pairing]

theorem exposed_vertical (P : Polygon) (a : ℤ)
    (hx : (a : ℝ) ∈ Prod.fst '' P.body) :
    {z ∈ P.body | z.1 = a} =
      segment ℝ ((a : ℝ),-P.flip.roof a) ((a : ℝ),P.roof a) := by
  have hc : Convex ℝ {z ∈ P.body | z.1 = a} := (Pick.convex_hull _).inter
    (convex_hyperplane (LinearMap.fst ℝ ℝ ℝ).isLinear _)
  have hk : IsCompact P.body := Pick.compact_hull _
  rw [roof, roof, body_flip]
  apply Subset.antisymm _ (hc.segment_subset ⟨Pick.lower_mem hk hx,rfl⟩
    ⟨Pick.upper_mem hk hx,rfl⟩)
  rintro ⟨u,y⟩ ⟨hy,he⟩
  change u = (a : ℝ) at he
  subst u
  have h : y ∈ segment ℝ (-Pick.upper (Pick.mirror '' P.body) a) (Pick.upper P.body a) := by
    rw [segment_eq_Icc (Pick.lower_le hk (Pick.upper_mem hk hx)), ← Pick.fiber_eq hk
      (show Convex ℝ P.body from Pick.convex_hull _) hx]
    exact hy
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := h
  refine ⟨u,v,hu,hv,huv,Prod.ext ?_ rfl⟩
  change u*a + v*a = (a : ℝ)
  rw [← add_mul,huv,one_mul]

end Polygon
end AlgebraicLifting.Intersection.Edge
