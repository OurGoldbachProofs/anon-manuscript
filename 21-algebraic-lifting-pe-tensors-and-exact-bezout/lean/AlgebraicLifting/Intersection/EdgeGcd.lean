import AlgebraicLifting.Intersection.EdgeArea

/-! # Lattice length of a non-vertical face

After division by the gcd, Bézout's identity shows that the integer
points lie at integral multiples of the resulting primitive step.
-/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Polygon

def length (P : Polygon) (s : ℝ) := Int.gcd (P.dx s) (P.dy s)
def stepX (P : Polygon) (s : ℝ) : ℤ := P.dx s / (P.length s : ℤ)
def stepY (P : Polygon) (s : ℝ) : ℤ := P.dy s / (P.length s : ℤ)

theorem scale_stepX (P : Polygon) (s : ℝ) :
    P.stepX s * (P.length s : ℤ) = P.dx s :=
  Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

theorem scale_stepY (P : Polygon) (s : ℝ) :
    P.stepY s * (P.length s : ℤ) = P.dy s :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)

theorem length_pos (P : Polygon) {s : ℝ} (hx : 0 < P.dx s) :
    0 < P.length s := Int.gcd_pos_of_ne_zero_left _ hx.ne'

theorem stepX_pos (P : Polygon) {s : ℝ} (hx : 0 < P.dx s) : 0 < P.stepX s := by
  apply (mul_lt_mul_iff_left₀ (show (0 : ℤ) < P.length s by exact_mod_cast P.length_pos hx)).mp
  rw [zero_mul, P.scale_stepX]; exact hx

theorem primitive (P : Polygon) {s : ℝ} (hx : 0 < P.dx s) :
    Int.gcd (P.stepX s) (P.stepY s) = 1 := by
  apply Nat.eq_of_mul_eq_mul_left (P.length_pos hx)
  rw [mul_one, mul_comm, ← Int.natAbs_natCast (P.length s), ← Int.gcd_mul_right,
    P.scale_stepX, P.scale_stepY, Int.natAbs_natCast]
  rfl

theorem stepY_eq (P : Polygon) {s : ℝ} (hx : 0 < P.dx s) :
    (P.stepY s : ℝ) = s * P.stepX s := by
  apply mul_right_cancel₀ (show (P.length s : ℝ) ≠ 0 by exact_mod_cast (P.length_pos hx).ne')
  rw [mul_assoc]
  have h₁ : (P.stepX s : ℝ) * P.length s = P.dx s := by exact_mod_cast P.scale_stepX s
  have h₂ : (P.stepY s : ℝ) * P.length s = P.dy s := by exact_mod_cast P.scale_stepY s
  rw [h₁,h₂,P.dy_eq]

theorem step_dvd (P : Polygon) {s : ℝ} (hx : 0 < P.dx s) {k z : ℤ}
    (h : s * (k : ℝ) = z) : P.stepX s ∣ k := by
  have he : P.stepY s * k = P.stepX s * z := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_mul, P.stepY_eq hx, ← h]
    ring
  have hp := Int.gcd_eq_gcd_ab (P.stepX s) (P.stepY s)
  rw [P.primitive hx, Nat.cast_one] at hp
  let a := Int.gcdA (P.stepX s) (P.stepY s)
  let b := Int.gcdB (P.stepX s) (P.stepY s)
  refine ⟨k*a + z*b, ?_⟩
  have h₁ : 1 = P.stepX s * a + P.stepY s * b := hp
  linarith only [congrArg (· * k) h₁, congrArg (· * b) he]

theorem length_zero (P : Polygon) {s : ℝ} (hx : P.dx s = 0) :
    P.dy s = 0 ∧ P.length s = 0 := by
  have hy : P.dy s = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [P.dy_eq, hx, Int.cast_zero, mul_zero]
  exact ⟨hy, by simp [length, hx, hy]⟩

theorem length_add (P Q : Polygon) (s : ℝ) :
    (P+Q).length s = P.length s + Q.length s := by
  rcases (P.dx_nonneg s).eq_or_lt with h|h
  · obtain ⟨hy,hl⟩ := P.length_zero h.symm
    rw [hl, zero_add, length, dx_add, dy_add, hy, ← h, zero_add, zero_add]; rfl
  have he : P.dx s * Q.dy s = Q.dx s * P.dy s := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_mul, P.dy_eq, Q.dy_eq]; ring
  have he' : P.dx s * Q.length s = Q.dx s * (P.length s : ℤ) := by
    have hc := Int.gcd_mul_left (P.dx s) (Q.dx s) (Q.dy s)
    rw [he, mul_comm (P.dx s) (Q.dx s), Int.gcd_mul_left] at hc
    have hg := congrArg Nat.cast (α := ℕ) (β := ℤ) hc
    simp only [Nat.cast_mul, Int.natAbs_of_nonneg h.le,
      Int.natAbs_of_nonneg (Q.dx_nonneg s)] at hg
    exact hg.symm
  apply Int.ofNat_inj.mp
  apply mul_left_cancel₀ h.ne'
  have hc := Int.gcd_mul_left (P.dx s) ((P+Q).dx s) ((P+Q).dy s)
  have hxy : P.dx s * (P+Q).dy s = (P+Q).dx s * P.dy s := by
    rw [dy_add, dx_add, mul_add, add_mul, he]
  rw [hxy, mul_comm (P.dx s) ((P+Q).dx s), Int.gcd_mul_left] at hc
  have hg := congrArg Nat.cast (α := ℕ) (β := ℤ) hc
  simp only [Nat.cast_mul, Int.natAbs_of_nonneg h.le,
    Int.natAbs_of_nonneg ((P+Q).dx_nonneg s)] at hg
  rw [Nat.cast_add, mul_add, he', ← add_mul, ← dx_add]
  exact hg.symm

end Polygon
end AlgebraicLifting.Intersection.Edge
