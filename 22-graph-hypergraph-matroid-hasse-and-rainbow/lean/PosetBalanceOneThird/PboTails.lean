import PosetBalanceOneThird.PboThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird


noncomputable section

/-- A i counts directed distances strictly above i. -/
def atom (A : ℕ → ℝ) (i : ℕ) := A i - A (i+1)

/-- A first-row test on the observed distance histograms. The two last
conditions use only the first row of the mass and tail ratio comparisons. -/
def shape (A B : ℕ → ℝ) : Prop :=
  0 < atom A 0 ∧ atom B 0 = atom A 0 ∧
  atom A 1 + atom B 1 ≤ 2 * atom A 0 ∧ 2 * atom A 1 ≤ A 0 ∧
  (∀ i, atom A 0 * atom A (i+1) ≤ atom A 1 * atom A i) ∧
  (∀ i, B 0 * B (i+1) ≤ B 1 * B i)

variable {A B T U : ℕ → ℝ}

theorem negative_moment (h : shape A B) (hB : ∀ i, 0 ≤ B i)
    (hu : ∀ i, U i = B i + U (i+1)) (hn : ∃ n, U n = 0) :
    U 0 ≤ B 0 * (B 0 / atom A 0) := by
  obtain ⟨n,hn⟩ := hn
  have hi : ∀ k i, i + k = n → atom A 0 * U i ≤ B 0 * B i := by
    intro k
    induction k with
    | zero =>
      intro i he
      rw [show i = n by omega,hn,mul_zero]
      exact mul_nonneg (hB _) (hB _)
    | succ k ih =>
      intro i he
      have ha := h.2.1
      change B 0 - B 1 = atom A 0 at ha
      rw [hu i]
      nlinarith only [ih (i+1) (by omega),h.2.2.2.2.2 i,congrArg (fun t => t * B i) ha]
  rw [← mul_div_assoc,le_div_iff₀ h.1,mul_comm]
  exact hi n 0 (by omega)

theorem ratio_bound (h : shape A B) (hp : 0 < B 0) :
    atom A 1 ≤ (1 + 1/(B 0 / atom A 0)) * atom A 0 := by
  have ha := h.2.1
  have hb := h.2.2.1
  have hc := h.2.2.2.2.2 1
  have ht := h.1
  rw [one_div,inv_div]
  field_simp
  unfold atom at ha hb hc ⊢
  nlinarith only [hc, mul_le_mul_of_nonneg_left hb hp.le,congrArg (fun t => t^2) ha,
    congrArg (fun t => t * B 0) ha]

theorem cumulative (h : shape A B) (hp : 0 < B 0) (ha : ∀ i, 0 ≤ atom A i)
    (k : ℕ) : A 0 + B 0 - A k ≤ B 0 * (1 + 1/(B 0 / atom A 0))^k := by
  let r := 1 + 1/(B 0 / atom A 0)
  have ha0 := h.1
  have hr : 0 < r := by unfold r; positivity
  have ht (i : ℕ) : atom A (i+1) ≤ r * atom A i := by
    apply le_of_mul_le_mul_left _ ha0
    apply le_trans (h.2.2.2.2.1 i)
    convert mul_le_mul_of_nonneg_right (ratio_bound h hp) (ha i) using 1
    unfold r
    ring
  have step : ∀ i, atom A i ≤ (r-1)*(A 0 + B 0 - A i) := by
    intro i
    induction i with
    | zero =>
      unfold r
      rw [add_sub_cancel_left,add_sub_cancel_left,one_div,inv_div,div_mul_cancel₀ _ hp.ne']
    | succ i ih =>
      apply (ht i).trans
      rw [show A 0 + B 0 - A (i+1) = A 0 + B 0 - A i + atom A i by unfold atom; ring]
      linarith only [ih]
  change _ ≤ B 0 * r^k
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := step k
    unfold atom at hs
    rw [pow_succ,← mul_assoc]
    linarith only [hs,mul_le_mul_of_nonneg_right ih hr.le]

theorem moment_line (h : shape A B) (hp : 0 < B 0) (ha : ∀ i, 0 ≤ atom A i)
    (ht : ∀ i, T i = A i + T (i+1)) (htn : ∀ i, 0 ≤ T i)
    (hu : U 0 ≤ B 0 * (B 0 / atom A 0)) (k : ℕ) :
    k * (A 0 + B 0) - B 0 * (B 0 / atom A 0) * (1 + 1/(B 0 / atom A 0))^k ≤
      T 0 - U 0 := by
  let t := B 0 / atom A 0
  have hp' : 0 < t := div_pos hp h.1
  have hk : k * (A 0 + B 0) - B 0 * t * (1 + 1/t)^k ≤ T 0 - U 0 - T k := by
    induction k with
    | zero => simpa [t] using (show -(B 0*t) ≤ T 0 - U 0 - T 0 by
        change U 0 ≤ B 0 * t at hu
        linarith)
    | succ k ih =>
      push_cast
      rw [pow_succ,← mul_assoc,mul_add _ 1 (1/t),mul_one,
        show B 0 * t * (1 + 1/t)^k * (1/t) = B 0 * (1 + 1/t)^k by field_simp]
      have he : A 0 + B 0 - A k ≤ B 0 * (1 + 1/t)^k := cumulative h hp ha k
      linarith only [he,ih,ht k]
  exact hk.trans (sub_le_self _ (htn k))

theorem coefficient_test (h : shape A B)
    (ha : ∀ i, 0 ≤ atom A i) (hb : ∀ i, 0 ≤ B i)
    (ht : ∀ i, T i = A i + T (i+1)) (htn : ∀ i, 0 ≤ T i)
    (hu : ∀ i, U i = B i + U (i+1)) (hn : ∃ n, U n = 0)
    (hd : T 0 - U 0 ≤ A 0 + B 0) :
    3 * (A 0 + B 0) ≤ 11 * B 0 := by
  have hm := negative_moment h hb hu hn
  have he := h.2.1
  unfold atom at he
  have hle : atom A 0 ≤ B 0 := by unfold atom; linarith [hb 1]
  have hp := h.1.trans_le hle
  apply threshold _ _ _ _ hp ((one_le_div h.1).mpr hle) hd _ (moment_line h hp ha ht htn hm)
  rw [div_div_eq_mul_div, mul_comm (B 0) (atom A 0),mul_div_cancel_right₀ _ hp.ne']
  have h2 := h.2.2.2.1
  unfold atom at h2 hm ⊢
  linarith only [ht 0,ht 1,ht 2,htn 3,h2,hm]

end
end PosetBalanceOneThird
