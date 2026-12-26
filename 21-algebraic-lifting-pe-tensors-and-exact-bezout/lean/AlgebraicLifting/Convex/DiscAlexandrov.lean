import AlgebraicLifting.Convex.DiscDiagonal

/-! # Strict Alexandrov inequality by principal-minor induction

In dimension greater than two, use one fixed positive definite argument
as the reference direction. Simultaneous congruence makes it the identity
and diagonalizes the symmetric test matrix. The diagonal estimate uses
strict negativity in dimension one less. Moving the reference direction
back to an arbitrary positive matrix gives the equality criterion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ
local notation "Big" => Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ

theorem discPair_congr (A : Fin n → Mat) (B C G : Mat) :
    discPair (fun i => Gᵀ * A i * G) (Gᵀ * B * G) (Gᵀ * C * G) =
      G.det ^ 2 * discPair A B C := by
  rw [discPair, discPair, ← mixedDisc_congr]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

theorem discPair_cons_congr (A : Fin n → Big) (D B C G : Big) :
    discPair (vecCons (Gᵀ * D * G) (fun i => Gᵀ * A i * G)) (Gᵀ * B * G) (Gᵀ * C * G) =
      G.det ^ 2 * discPair (vecCons D A) B C := by
  rw [← discPair_congr]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem discNegative_step (A : Fin n → Big) (ha : ∀ i, (A i).PosDef)
    {D : Big} (hd : D.PosDef)
    (ih : ∀ U : Fin n → Mat, (∀ i, (U i).PosDef) → discNegative U 1) :
    discNegative (vecCons D A) D := by
  intro C hc hz hn
  obtain ⟨G, x, hg, he, hx⟩ := simultaneous_diagonal hd hc
  let U := fun i => Gᵀ * A i * G
  have hu (i : Fin n) : (U i).PosDef := posDef_congr (ha i) hg
  have hne : diagonal x ≠ 0 := by
    intro hzero
    have hh : Gᵀ * C * G = Gᵀ * 0 * G := by rw [hx, hzero, mul_zero, zero_mul]
    exact hn (((isUnit_transpose G).mpr hg).mul_left_cancel (hg.mul_right_cancel hh))
  have h0 : discPair (vecCons 1 U) 1 (diagonal x) = 0 := by
    rw [← he, ← hx, discPair_cons_congr, hz, mul_zero]
  have h := discNegative_diagonal U hu
    (fun i => ih _ (minorTail_pos hu i)) x h0 hne
  rw [← hx, ← he, discPair_cons_congr] at h
  exact neg_of_mul_neg_right h (sq_nonneg G.det)

/-- The quadratic form has a single positive direction and is negative
definite on every orthogonal complement of a positive definite matrix. -/
theorem discNegative_posDef (A : Fin n → Mat) (ha : ∀ i, (A i).PosDef)
    {B : Mat} (hb : B.PosDef) : discNegative A B := by
  induction n with
  | zero => exact (discNegative_two A).change_direction ha PosDef.one hb
  | succ n ih =>
    let U := fun i : Fin n => A i.succ
    have h := discNegative_step U (fun i => ha i.succ) (ha 0)
      (fun V hv => ih V hv PosDef.one)
    have he : vecCons (A 0) U = A := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he] at h
    exact h.change_direction ha (ha 0) hb

/-- Alexandrov's inequality for positive definite coefficients and every
symmetric test matrix, including indefinite test matrices. -/
theorem alexandrov (A : Fin n → Mat) {B C : Mat}
    (ha : ∀ i, (A i).PosDef) (hb : B.PosDef) (hc : C.IsSymm) :
    discPair A B B * discPair A C C ≤ discPair A B C ^ 2 := by
  have h := ((discNegative_posDef A ha hb).bound ha hb hc).1
  rw [mul_comm]
  exact (le_div_iff₀ (discPair_pos A ha hb hb)).mp h

/-- Strict Alexandrov inequality in every dimension at least two. -/
theorem alexandrov_strict (A : Fin n → Mat) {B C : Mat}
    (ha : ∀ i, (A i).PosDef) (hb : B.PosDef) (hc : C.IsSymm)
    (hn : ¬ ∃ t : ℝ, C = t • B) :
    discPair A B B * discPair A C C < discPair A B C ^ 2 := by
  have h := ((discNegative_posDef A ha hb).bound ha hb hc).2 hn
  rw [mul_comm]
  exact (lt_div_iff₀ (discPair_pos A ha hb hb)).mp h

/-- Equality holds precisely for proportional matrices. -/
theorem alexandrov_eq_iff (A : Fin n → Mat) {B C : Mat}
    (ha : ∀ i, (A i).PosDef) (hb : B.PosDef) (hc : C.IsSymm) :
    discPair A B B * discPair A C C = discPair A B C ^ 2 ↔ ∃ t : ℝ, C = t • B := by
  constructor
  · intro he
    by_contra hn
    exact (alexandrov_strict A ha hb hc hn).ne he
  · rintro ⟨t, rfl⟩
    rw [discPair_smul, discPair_symm A B (t • B), discPair_smul]
    ring

theorem continuous_discPair {A : ℝ → Fin n → Mat} {B C : ℝ → Mat}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) :
    Continuous fun t => discPair (A t) (B t) (C t) :=
  continuous_mixedDisc.comp (hb.matrixVecCons (hc.matrixVecCons ha))

/-- The full closed-cone version. Perturb all fixed slots and the positive
direction by εI and pass to ε = 0 from the right. -/
theorem alexandrov_psd (A : Fin n → Mat) {B C : Mat}
    (ha : ∀ i, (A i).PosSemidef) (hb : B.PosSemidef) (hc : C.IsSymm) :
    discPair A B B * discPair A C C ≤ discPair A B C ^ 2 := by
  let U : ℝ → Fin n → Mat := fun t i => A i + t • (1 : Mat)
  let V : ℝ → Mat := fun t => B + t • (1 : Mat)
  have hu : Continuous U := continuous_pi fun _ =>
    continuous_const.add (continuous_id.smul continuous_const)
  have hv : Continuous V := continuous_const.add (continuous_id.smul continuous_const)
  have hw : Continuous (fun _ : ℝ => C) := continuous_const
  have h := le_at_zero_of_pos_pencil
    ((continuous_discPair hu hv hv).mul (continuous_discPair hu hw hw))
    ((continuous_discPair hu hv hw).pow 2)
    (fun t ht => alexandrov (U t) (fun i => posDef_add_eps (ha i) ht)
      (posDef_add_eps hb ht) hc)
  simpa [U, V] using h

end AlgebraicLifting.Convex
