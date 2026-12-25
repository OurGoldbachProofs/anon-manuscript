import AlgebraicLifting.Intersection.EdgeLength

/-! # Primitive outer normals and lattice edges

For a finite slope we keep the upper or lower exposed chord, and for
the two horizontal normals we keep the extreme vertical chords. The
filter discards every chord of zero length. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

def pairing (n : ℤ × ℤ) (z : ℝ × ℝ) : ℝ := n.1 * z.1 + n.2 * z.2

/-- The support function is evaluated on the finite generating set. -/
def h (P : Polygon) (n : ℤ × ℤ) := P.pts.sup' P.ne (fun p => pairing n (Pick.embed p))

theorem le_h (P : Polygon) (n : ℤ × ℤ) {z : ℝ × ℝ} (hz : z ∈ P.body) :
    pairing n z ≤ P.h n := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ := (n.1 : ℝ) • LinearMap.fst ℝ ℝ ℝ +
    (n.2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
  have he : P.body ⊆ {x | L x ≤ P.h n} := by
    apply convexHull_min _ (convex_halfSpace_le L.isLinear _)
    rintro _ ⟨p,hp,rfl⟩
    exact Finset.le_sup' (fun p => pairing n (Pick.embed p)) (show p ∈ P.pts from hp)
  exact he hz

theorem isGreatest_h (P : Polygon) (n : ℤ × ℤ) :
    IsGreatest (pairing n '' P.body) (P.h n) := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup' P.ne (fun p => pairing n (Pick.embed p))
  refine ⟨⟨_,Pick.mem_hull hp, he.symm⟩, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact P.le_h n hz

theorem h_right (P : Polygon) : P.h (1,0) = P.xmax := by
  apply le_antisymm (Finset.sup'_le P.ne _ (fun p hp => by
    simpa [pairing, Pick.embed] using P.le_xmax hp))
  have H := P.le_h (1,0) (Pick.mem_hull (P.right_mem (P.slopes.min' P.slopes_ne)))
  simpa only [h, pairing, Pick.embed, xmax, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] using H

theorem h_left (P : Polygon) : P.h (-1,0) = -(P.xmin : ℝ) := by
  apply le_antisymm (Finset.sup'_le P.ne _ (fun p hp => by
    simpa [pairing, Pick.embed] using P.xmin_le hp))
  have H := P.le_h (-1,0) (Pick.mem_hull (P.left_mem (P.slopes.max' P.slopes_ne)))
  simpa only [h, pairing, Pick.embed, xmin, Int.cast_neg, Int.cast_one, Int.cast_zero,
    neg_one_mul, zero_mul, add_zero] using H

theorem h_flip (Q : Polygon) (a b : ℤ) : Q.h (a,-b) = Q.flip.h (a,b) := by
  have he : pairing (a,-b) '' Q.body = pairing (a,b) '' Q.flip.body := by
    rw [body_flip, image_image]
    congr 1
    funext x
    simp [pairing, Pick.mirror_apply]
  exact (Q.isGreatest_h (a,-b)).unique (he.symm ▸ Q.flip.isGreatest_h (a,b))

theorem length_ne (P : Polygon) {s : ℝ} (h : 0 < P.length s) : 0 < P.dx s :=
  lt_of_le_of_ne (P.dx_nonneg s) (fun he => h.ne' (P.length_zero he.symm).2)

theorem normal_pairing (P : Polygon) {s : ℝ} (hx : 0 < P.dx s) (p : ℤ × ℤ) :
    pairing (-P.stepY s,P.stepX s) (Pick.embed p) = P.stepX s * score s p := by
  simp only [pairing, Pick.embed, Int.cast_neg, P.stepY_eq hx, score]
  ring

theorem h_top (P Q : Polygon) {s : ℝ} (hx : 0 < P.dx s) :
    Q.h (-P.stepY s,P.stepX s) = P.stepX s * Q.support s := by
  apply le_antisymm
  · apply Finset.sup'_le Q.ne
    intro p hp
    rw [P.normal_pairing hx]
    exact mul_le_mul_of_nonneg_left (Q.score_le s hp) (Int.cast_nonneg (P.stepX_pos hx).le)
  rw [show Q.support s = score s (Q.left s) from rfl, ← P.normal_pairing hx]
  exact Q.le_h _ (Pick.mem_hull (Q.left_mem s))

theorem h_top_mul (P Q : Polygon) (s : ℝ) :
    P.length s * Q.h (-P.stepY s,P.stepX s) = P.dx s * Q.support s := by
  rcases (P.dx_nonneg s).eq_or_lt with h|h
  · rw [(P.length_zero h.symm).2, ← h, Nat.cast_zero, Int.cast_zero, zero_mul, zero_mul]
  rw [P.h_top Q h, ← mul_assoc, mul_comm (P.length s : ℝ)]
  congr 1
  exact_mod_cast P.scale_stepX s

def leftY (P : Polygon) : ℤ := (P.left (P.slopes.max' P.slopes_ne)).2
def rightY (P : Polygon) : ℤ := (P.right (P.slopes.min' P.slopes_ne)).2
def riseL (P : Polygon) : ℤ := P.leftY + P.flip.leftY
def riseR (P : Polygon) : ℤ := P.rightY + P.flip.rightY

theorem cast_riseL (P : Polygon) : (P.riseL : ℝ) = P.height P.xmin := by
  rw [riseL, Int.cast_add, height, ← P.flip_extrema.1]
  rw [show P.roof P.flip.xmin = P.roof P.xmin by rw [P.flip_extrema.1]]
  exact congrArg₂ (· + ·) (P.left_height _).symm (P.flip.left_height _).symm

theorem cast_riseR (P : Polygon) : (P.riseR : ℝ) = P.height P.xmax := by
  rw [riseR, Int.cast_add, height, ← P.flip_extrema.2]
  rw [show P.roof P.flip.xmax = P.roof P.xmax by rw [P.flip_extrema.2]]
  exact congrArg₂ (· + ·) (P.right_height _).symm (P.flip.right_height _).symm

theorem riseL_nonneg (P : Polygon) : 0 ≤ P.riseL :=
  (Int.cast_nonneg_iff (R := ℝ)).mp (P.cast_riseL.symm ▸
    P.height_nonneg le_rfl P.xmin_le_xmax)
theorem riseR_nonneg (P : Polygon) : 0 ≤ P.riseR :=
  (Int.cast_nonneg_iff (R := ℝ)).mp (P.cast_riseR.symm ▸
    P.height_nonneg P.xmin_le_xmax le_rfl)

abbrev Direction := (ℝ ⊕ ℝ) ⊕ Bool

def normal (P : Polygon) : Direction → ℤ × ℤ
  | .inl (.inl s) => (-P.stepY s, P.stepX s)
  | .inl (.inr s) => (-P.flip.stepY s, -P.flip.stepX s)
  | .inr true => (1,0)
  | .inr false => (-1,0)

def edgeLength (P : Polygon) : Direction → ℕ
  | .inl (.inl s) => P.length s
  | .inl (.inr s) => P.flip.length s
  | .inr true => P.riseR.natAbs
  | .inr false => P.riseL.natAbs

def fan (P : Polygon) : Finset Direction :=
  (P.slopes.disjSum P.flip.slopes).disjSum Finset.univ

def edges (P : Polygon) := P.fan.filter (fun e => 0 < P.edgeLength e)

theorem normal_primitive (P : Polygon) {e : Direction} (he : e ∈ P.edges) :
    Int.gcd (P.normal e).1 (P.normal e).2 = 1 := by
  have h := (Finset.mem_filter.mp he).2
  rcases e with (s | s) | (_|_)
  · simpa [normal, Int.gcd, Nat.gcd_comm] using P.primitive (s := s) (P.length_ne h)
  · simpa [normal, Int.gcd, Nat.gcd_comm] using P.flip.primitive (s := s) (P.flip.length_ne h)
  · simp [normal, Int.gcd]
  · simp [normal, Int.gcd]

end Polygon
end AlgebraicLifting.Intersection.Edge
