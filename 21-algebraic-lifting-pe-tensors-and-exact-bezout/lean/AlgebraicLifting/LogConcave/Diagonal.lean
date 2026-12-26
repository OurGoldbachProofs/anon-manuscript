import AlgebraicLifting.LogConcave.Slots

/-! The mixed form at a diagonal tuple is nonpositive on the hyperplane
orthogonal to the diagonal direction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}


set_option maxHeartbeats 600000 in
theorem difference_bound (hij : i ≠ j) (r : Body R) (p : Body P) (q : Body Q)
    {t : ℝ} (ht : 0 < t) (hx : X = R + t • Q) :
    form i j X X X * quad (form i j X) P Q ≤ (form i j X X P - form i j X X Q)^2 := by
  have x : Body X := hx.symm ▸ r.add (q.smul _)
  let Y := R + t • P
  have y : Body Y := r.add (p.smul _)
  let B := form i j X
  have sym (U V) : B U V = B V U := pair_symm hij _ _ _
  have lift (U) (u : Body U) : B Y U = B X U + t * (B P U - B Q U) := by
    simpa only [one_mul, one_smul, mul_one] using
      tangent_identity i j x r p q u zero_le_one zero_le_one ht.le hx
  have h : B X X * B Y Y ≤ B Y X ^ 2 := form_support hij x y
  rw [lift Y y, sym X Y, sym P Y, sym Q Y, lift X x, lift P p, lift Q q, sym Q P,
    sym P X, sym Q X] at h
  change B X X * quad B P Q ≤ (B X P - B X Q)^2
  unfold quad
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [h]

theorem reference_limit (i j : ι) (r : Body R) (p : Body P) (q : Body Q) :
    Tendsto (fun t : ℝ => form i j (R + t • Q) (R + t • Q) P)
      (𝓝[>] 0) (𝓝 (form i j R R P)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (form_right i j r q r p).add (ht.mul (form_right i j r q q p))
  rw [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (pair_pencil i j (fun _ => r.add (q.smul t)) r q p (le_of_lt ht)).symm

theorem diagonal_index (hij : i ≠ j) (r : Body R) (p : Body P) (q : Body Q) :
    form i j R R R * quad (form i j R) P Q ≤ (form i j R R P - form i j R R Q)^2 := by
  rw [form_diag i j r, quad]
  refine le_of_tendsto_of_tendsto
    (((volume_right r q).const_mul ((Fintype.card ι).factorial : ℝ)).mul
      (((form_right i j r q p p).add (form_right i j r q q q)).sub
        ((form_right i j r q p q).const_mul 2)))
    (((reference_limit i j r p q).sub (reference_limit i j r q q)).pow 2) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e := difference_bound hij r p q (show 0 < t from ht) rfl
  rw [form_diag i j (r.add (q.smul t))] at e
  exact e

theorem plane : Alexandrov 0 := by
  intro F _ R r P p Q q
  have he : F = fun _ => R := funext fun i => Fin.elim0 i
  rw [he]
  simp only [quad, slots_repeat]
  exact diagonal_index (Ne.symm (Fin.succ_ne_zero _)) r p q

end AlgebraicLifting.LogConcave
