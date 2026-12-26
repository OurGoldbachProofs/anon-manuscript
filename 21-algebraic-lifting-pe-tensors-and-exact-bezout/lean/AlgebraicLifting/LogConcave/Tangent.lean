import AlgebraicLifting.LogConcave.Pair

/-! The index calculation on a two-dimensional space of variations.
At X = R + t Q the direction bP - aQ is realized by comparing two
actual bodies. Only nonnegative dilations and Minkowski sums occur. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}


theorem determinant_bound {p q c a b t v : ℝ} (hq : 0 < q) (hb : 0 < b)
    (ht : 0 < t) (hv : 0 < v)
    (h : v * (a^2*v + t^2*(b^2*p - 2*a*b*c + a^2*q)) ≤ (a*v)^2) :
    p*q ≤ c^2 := by
  have hh : b^2*p - 2*a*b*c + a^2*q ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (mul_pos hv (sq_pos_of_pos ht))
    linarith only [h]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  linarith only [mul_nonpos_of_nonneg_of_nonpos hq.le hh, sq_nonneg (a*q-b*c)]

theorem tangent_identity (i j : ι) (x : Body X) (r : Body R) (p : Body P) (q : Body Q)
    (z : Body Z) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hx : X = R + t • Q) :
    form i j X (a • R + (t*b) • P) Z =
      a * form i j X X Z + t * (b * form i j X P Z - a * form i j X Q Z) := by
  subst X
  unfold form
  rw [pair_pencil i j (fun _ => x) (r.smul a) p z (mul_nonneg ht hb),
    pair_scale i j (fun _ => x) r z ha,
    pair_pencil i j (fun _ => x) r q z ht]
  ring

set_option maxHeartbeats 700000 in
theorem tangent_determinant (hij : i ≠ j) (r : Body R) (p : Body P) (q : Body Q)
    {t : ℝ} (ht : 0 < t) (hx : X = R + t • Q) :
    form i j X P P * form i j X Q Q ≤ form i j X P Q ^ 2 := by
  have x : Body X := hx.symm ▸ r.add (q.smul _)
  let B := form i j X
  have sym (U V) : B U V = B V U := pair_symm hij _ _ _
  have nn {U V} (u : Body U) (v : Body V) : 0 ≤ B U V :=
    pair_nonneg i j (fun _ => x) u v
  have along (U) (u : Body U) : B X U = B R U + t * B Q U := by
    calc
      B X U = B (R + t • Q) U := congrArg (fun W => B W U) hx
      _ = _ := pair_pencil i j (fun _ => x) r q u ht.le
  change B P P * B Q Q ≤ B P Q ^ 2
  rcases (nn q q).eq_or_lt with hq|hq
  · rw [← hq, mul_zero]
    exact sq_nonneg _
  let a := B P X
  let b := B Q X
  have ha : 0 ≤ a := nn p x
  have hb : 0 < b := by
    unfold b
    rw [sym Q X, along Q q]
    exact add_pos_of_nonneg_of_pos (nn r q) (mul_pos ht hq)
  have hv : 0 < B X X := by
    rw [along X x]
    exact add_pos_of_nonneg_of_pos (nn r x) (mul_pos ht hb)
  let Y := a • R + (t*b) • P
  have y : Body Y := (r.smul _).add (p.smul _)
  have lift (U) (u : Body U) :
      B Y U = a * B X U + t * (b * B P U - a * B Q U) :=
    tangent_identity i j x r p q u ha hb.le ht.le hx
  have h₁ : B Y X = a * B X X := by
    rw [lift X x]
    change _ + t * (b * a - a * b) = _
    ring
  have h₂ : B Y Y = a^2 * B X X + t^2 * (b^2 * B P P - 2*a*b*B P Q + a^2 * B Q Q) := by
    rw [lift Y y, sym X Y, h₁, sym P Y, sym Q Y, lift P p, lift Q q, sym Q P,
      sym X P, sym X Q]
    change _ + t * (b * (a * a + _) - a * (a * b + _)) = _
    ring
  apply determinant_bound hq hb ht hv (a := a)
  rw [← h₂, ← h₁]
  exact form_support hij x y

end AlgebraicLifting.LogConcave
