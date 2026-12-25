import AlgebraicLifting.Intersection.PickSegment
import AlgebraicLifting.Intersection.EdgeFormula

/-! # Point, segment and polygon cases of the lattice identity -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge.Polygon
open Set MeasureTheory Pick
open scoped Pointwise

theorem mixedArea_flat_sum (P Q : Polygon) (h : interior (P.body + Q.body) = ∅) :
    P.mixedArea Q = 0 := by
  have hz := (P+Q).area_of_empty_interior (by rwa [body_add])
  rw [body_add] at hz
  refine le_antisymm ?_ (P.mixedArea_nonneg Q)
  rw [mixedArea, hz]
  exact sub_nonpos.mpr ((sub_nonpos.mpr measureReal_nonneg).trans measureReal_nonneg)

/-- Two segments spanning the plane contribute their relative interior corrections. -/
theorem mixedArea_segments (P Q : Polygon) (p q u v : ℤ × ℤ)
    (hp : P.body = segment ℝ (embed p) (embed q))
    (hq : Q.body = segment ℝ (embed u) (embed v))
    (hs : (interior (P.body + Q.body)).Nonempty) :
    P.mixedArea Q = (inside (P.body + Q.body) : ℝ) +
      Int.gcd (q.1-p.1) (q.2-p.2) + Int.gcd (v.1-u.1) (v.2-u.2) - 1 := by
  rw [mixedArea_signed, signedInside_segment P p q hp, signedInside_segment Q u v hq,
    signedInside, body_add, ite_eq_left hs]
  ring

theorem mixedArea_segment_full (P Q : Polygon) (p q : ℤ × ℤ)
    (hp : P.body = segment ℝ (embed p) (embed q)) (hq : (interior Q.body).Nonempty) :
    P.mixedArea Q = (inside (P.body + Q.body) : ℝ) - inside Q.body +
      Int.gcd (q.1-p.1) (q.2-p.2) := by
  have ne : P.body.Nonempty := ⟨_, hp.symm ▸ left_mem_segment ℝ (embed p) (embed q)⟩
  have hs : (interior (P.body + Q.body)).Nonempty :=
    (ne.add hq).mono ((subset_interior_iff_isOpen.mpr isOpen_interior.add_left).trans
      (interior_mono (add_subset_add (Subset.refl _) interior_subset)))
  rw [mixedArea_signed, signedInside_segment P p q hp, signedInside, body_add,
    ite_eq_left hs, signedInside, ite_eq_left hq]
  ring

/-- Ordinary ambient interior counts give the wrong answer even for two points. -/
theorem point_counterexample (P Q : Polygon) {p q : ℝ × ℝ}
    (hp : P.body = {p}) (hq : Q.body = {q}) :
    P.mixedArea Q ≠ (inside (P.body + Q.body) : ℝ) - inside P.body - inside Q.body + 1 := by
  have z (x : ℝ × ℝ) : inside {x} = 0 := by
    have h := segment_empty_interior x x
    rw [segment_same] at h
    simp [inside,h,count,lattice]
  rw [mixedArea_point P Q hq, hp, hq, singleton_add_singleton, z, z, z]
  norm_num

end AlgebraicLifting.Intersection.Edge.Polygon
