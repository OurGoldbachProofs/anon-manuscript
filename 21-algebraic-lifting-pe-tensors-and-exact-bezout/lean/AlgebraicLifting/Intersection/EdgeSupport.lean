import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Exposed upper faces and their addition

A direction of positive second coordinate is parametrized by its slope
`s`, with supporting covector `(-s,1)`. Keeping both endpoints of the
exposed face works even when the polygon is a point or a segment. -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

@[ext] structure Polygon where
  pts : Finset (ℤ × ℤ)
  ne : pts.Nonempty

namespace Polygon
instance : Add Polygon := ⟨fun P Q => ⟨P.pts + Q.pts, P.ne.add Q.ne⟩⟩

def flip (P : Polygon) : Polygon :=
  ⟨P.pts.image (fun p => (p.1,-p.2)), P.ne.image _⟩

theorem flip_add (P Q : Polygon) : (P + Q).flip = P.flip + Q.flip := by
  apply Polygon.ext
  ext p
  change p ∈ Finset.image _ (P.pts + Q.pts) ↔ p ∈ P.flip.pts + Q.flip.pts
  simp only [flip, Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by simp [add_comm]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, by simp [add_comm]⟩

/-- Pairing with the upper covector. -/
def score (s : ℝ) (p : ℤ × ℤ) : ℝ := p.2 - s * p.1

theorem score_add (s : ℝ) (p q : ℤ × ℤ) : score s (p + q) = score s p + score s q := by
  simp only [score, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

/-- Maximize the covector, then use the sign of `d` to choose a side. -/
def IsEnd (P : Polygon) (s : ℝ) (d : ℤ) (p : ℤ × ℤ) : Prop :=
  p ∈ P.pts ∧ ∀ q ∈ P.pts, score s q ≤ score s p ∧
    (score s q = score s p → d * q.1 ≤ d * p.1)

theorem exists_end (P : Polygon) (s : ℝ) (d : ℤ) : ∃ p, IsEnd P s d p := by
  classical
  obtain ⟨r, hr, hmax⟩ := P.pts.exists_max_image (score s) P.ne
  obtain ⟨p, hp, hm⟩ := (P.pts.filter (fun q => score s q = score s r)).exists_max_image
    (fun q => d * q.1) ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hp
  exact ⟨p, hmem, fun q hq => ⟨(hmax q hq).trans_eq he.symm, fun eq =>
    hm q (Finset.mem_filter.mpr ⟨hq, eq.trans he⟩)⟩⟩

def endpoint (P : Polygon) (s : ℝ) (d : ℤ) := (P.exists_end s d).choose
def left (P : Polygon) (s : ℝ) := P.endpoint s (-1)
def right (P : Polygon) (s : ℝ) := P.endpoint s 1
def support (P : Polygon) (s : ℝ) := score s (P.left s)

theorem endpoint_spec (P : Polygon) (s : ℝ) (d : ℤ) :
    IsEnd P s d (P.endpoint s d) := (P.exists_end s d).choose_spec

theorem left_mem (P : Polygon) (s : ℝ) : P.left s ∈ P.pts := (P.endpoint_spec s (-1)).1
theorem right_mem (P : Polygon) (s : ℝ) : P.right s ∈ P.pts := (P.endpoint_spec s 1).1

theorem score_le (P : Polygon) (s : ℝ) {p : ℤ × ℤ} (hp : p ∈ P.pts) :
    score s p ≤ P.support s := ((P.endpoint_spec s (-1)).2 p hp).1

theorem score_right (P : Polygon) (s : ℝ) : score s (P.right s) = P.support s :=
  le_antisymm (P.score_le s (P.right_mem s))
    (((P.endpoint_spec s 1).2 _ (P.left_mem s)).1)

theorem left_le (P : Polygon) (s : ℝ) {p : ℤ × ℤ} (hp : p ∈ P.pts)
    (he : score s p = P.support s) : (P.left s).1 ≤ p.1 := by
  simpa [left] using ((P.endpoint_spec s (-1)).2 p hp).2 he

theorem le_right (P : Polygon) (s : ℝ) {p : ℤ × ℤ} (hp : p ∈ P.pts)
    (he : score s p = P.support s) : p.1 ≤ (P.right s).1 := by
  simpa [right] using ((P.endpoint_spec s 1).2 p hp).2 (he.trans (P.score_right s).symm)

theorem ordered (P : Polygon) (s : ℝ) : (P.left s).1 ≤ (P.right s).1 :=
  P.left_le s (P.right_mem s) (P.score_right s)

theorem eq_of_score {s : ℝ} {p q : ℤ × ℤ} (he : score s p = score s q)
    (hx : p.1 = q.1) : p = q := by
  simp only [score, hx, sub_left_inj, Int.cast_inj] at he
  exact Prod.ext hx he

theorem unique {P : Polygon} {s : ℝ} {d : ℤ} {p q : ℤ × ℤ}
    (hd : d ≠ 0) (h : IsEnd P s d p) (k : IsEnd P s d q) : p = q := by
  have hp := h.2 _ k.1
  have hq := k.2 _ h.1
  have he := le_antisymm hq.1 hp.1
  exact eq_of_score he (mul_left_cancel₀ hd (le_antisymm (hq.2 he) (hp.2 he.symm)))

theorem endpoint_add (P Q : Polygon) (s : ℝ) {d : ℤ} (hd : d ≠ 0) :
    (P + Q).endpoint s d = P.endpoint s d + Q.endpoint s d := by
  have hp := P.endpoint_spec s d
  have hq := Q.endpoint_spec s d
  apply unique hd ((P + Q).endpoint_spec s d)
  refine ⟨Finset.mem_add.mpr ⟨_, hp.1, _, hq.1, rfl⟩, ?_⟩
  intro r hr
  obtain ⟨p, h₁, q, h₂, rfl⟩ := Finset.mem_add.mp hr
  obtain ⟨a, b⟩ := hp.2 p h₁
  obtain ⟨c, e⟩ := hq.2 q h₂
  rw [score_add, score_add, Prod.fst_add, Prod.fst_add, mul_add, mul_add]
  exact ⟨add_le_add a c, fun h => add_le_add (b (by linarith)) (e (by linarith))⟩

theorem left_add (P Q : Polygon) (s : ℝ) :
    (P + Q).left s = P.left s + Q.left s := P.endpoint_add Q s (by decide)
theorem right_add (P Q : Polygon) (s : ℝ) :
    (P + Q).right s = P.right s + Q.right s := P.endpoint_add Q s (by decide)
theorem support_add (P Q : Polygon) (s : ℝ) :
    (P + Q).support s = P.support s + Q.support s := by
  simp only [support, left_add, score_add]

end Polygon
end AlgebraicLifting.Intersection.Edge
