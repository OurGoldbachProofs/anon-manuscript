import AlgebraicLifting.OddTensor.LiftTests

/-! # Odd-dimensional alternating backgrounds -/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

variable {H K : Square n (ZMod p)[X]}

theorem wedge_rotate (D : Square n (ZMod p)[X]) (v : Fin n → (ZMod p)[X])
    (i j k : Fin n) : wedge D v i j k = wedge D v j k i := by
  unfold wedge
  ac_rfl

theorem wedge_pivot (hp : 3 ≤ p) (hn : Odd n) (h : Admissible H K) (i j k l : Fin n) :
    H l l * wedge (K.map derivative) (H.col l) i j k = 0 := by
  have e := triple_wedge hp hn h j k l
  have f := triple_wedge hp hn h k i l
  have g := triple_wedge hp hn h i j l
  simp only [wedge, Matrix.col, Matrix.transpose_apply, Matrix.map_apply,
    h.skew i l, h.skew j l, h.skew k l, derivative_neg] at e f g ⊢
  linear_combination H i l * e + H j l * f + H k l * g

theorem wedge_shear (hp : 3 ≤ p) (hn : Odd n) (h : Admissible H K)
    {i j k l m : Fin n} (hi : i ≠ l) (hj : j ≠ l) (hk : k ≠ l) (hl : l ≠ m)
    (t : ZMod p) :
    (H l l + C t * H l m + C t * (H l m + C t * H m m)) *
      (wedge (K.map derivative) (H.col l) i j k +
       C t * wedge (K.map derivative) (H.col m) i j k) = 0 := by
  have e := wedge_pivot hp hn (h.shear_test hl t) i j k l
  rw [shear_diag, h.symm.apply l m] at e
  simp only [wedge, Matrix.col, Matrix.transpose_apply, Matrix.map_apply,
    shear_fixed t K hj hk, shear_fixed t K hk hi, shear_fixed t K hi hj,
    shear_col t H hi, shear_col t H hj, shear_col t H hk] at e ⊢
  linear_combination e

/-- Two opposite shears recover the columns with zero diagonal as well. -/
theorem odd_columns (hp : 3 ≤ p) (hn : Odd n) (h : Admissible H K) : WedgeCondition H K := by
  intro i j k l
  by_cases hi : i = l
  · subst i
    rw [wedge_rotate]
    exact triple_wedge hp hn h _ _ _
  by_cases hj : j = l
  · subst j
    rw [← wedge_rotate _ _ k]
    exact triple_wedge hp hn h _ _ _
  by_cases hk : k = l
  · subst k
    exact triple_wedge hp hn h _ _ _
  by_contra hw
  have hl := (mul_eq_zero.mp (wedge_pivot hp hn h i j k l)).resolve_right hw
  have h₀ (m : Fin n) : H m l = 0 := by
    by_cases hm : l = m
    · subst m
      exact hl
    have a := wedge_shear hp hn h hi hj hk hm 1
    have b := wedge_shear hp hn h hi hj hk hm (-1)
    have c := wedge_pivot hp hn h i j k m
    simp only [hl, map_one, map_neg] at a b
    rw [h.symm.apply l m]
    apply (mul_eq_zero.mp (show H l m * wedge (K.map derivative) (H.col l) i j k = 0
      from ?_)).resolve_right hw
    apply (mul_eq_zero.mp (show 2 * 2 * (H l m *
      wedge (K.map derivative) (H.col l) i j k) = 0 from ?_)).resolve_left
      (mul_ne_zero (two_ne hp) (two_ne hp))
    linear_combination a - b - 2 * c
  exact hw (by simp [wedge, Matrix.col, h₀])

theorem alternating_odd_iff (hp : 3 ≤ p) (hn : Odd n) (L : Square n (ZMod p)[X]) :
    Universal Alternating L ↔ Stationary (sym L) ∧ WedgeCondition (sym L) (skew L) := by
  constructor
  · intro h
    have a := admissible_split hp h
    exact ⟨odd_stationary hp hn a, odd_columns hp hn a⟩
  · rintro ⟨hh, hk⟩
    have e := odd_sufficient hp hn _ _ (sym_isSymm L) (skew_isSkew L) hh hk
    rwa [sym_add_skew hp] at e

end AlgebraicLifting.OddTensor.Lift
