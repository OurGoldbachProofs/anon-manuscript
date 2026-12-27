module
public import InterlacingAndEntropy.EntropyPermanent

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

open Equiv
variable {I : Type} [Fintype I] [DecidableEq I]

theorem largest_entries (c : I → ℝ) (r : ℕ) (hr : r ≤ Fintype.card I) :
    ∃ s : Finset I, #s = r ∧ ∀ a ∈ s, ∀ b ∉ s, c b ≤ c a := by
  obtain ⟨s, hs, hm⟩ := exists_max_image (powersetCard r (univ : Finset I))
    (fun s => ∑ i ∈ s, c i) (powersetCard_nonempty.mpr (by simpa using hr))
  have hc := (mem_powersetCard.mp hs).2
  refine ⟨s, hc, fun a ha b hb => ?_⟩
  have hn : b ∉ s.erase a := fun h => hb (mem_erase.mp h).2
  have h := hm (insert b (s.erase a)) (mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_insert_of_notMem hn, card_erase_add_one ha, hc]⟩)
  rw [sum_insert hn, ← add_sum_erase s c ha] at h
  exact le_of_add_le_add_right h

theorem round_linear (c x : I → ℝ) (r : ℕ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hr : ∑ i, x i = r) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∑ i, y i) = r ∧
      ∑ i, x i * c i ≤ ∑ i, y i * c i := by
  have hn : r ≤ Fintype.card I := by
    have h : ∑ i, x i ≤ ∑ _i : I, (1 : ℝ) := sum_le_sum fun i _ => (hx i).2
    rw [hr, sum_const, nsmul_eq_mul, card_univ, mul_one] at h
    exact_mod_cast h
  obtain ⟨s, hs, hm⟩ := largest_entries c r hn
  let y (i : I) : ℝ := if i ∈ s then 1 else 0
  have hy : ∑ i, y i = r := by simp [y, hs]
  refine ⟨y, fun i => by unfold y; split <;> simp, hy, ?_⟩
  by_cases h : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := exists_min_image s c h
    have he : ∑ i, x i * (c i - c a) ≤ ∑ i, y i * (c i - c a) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [y, ite_eq_left hi]
        exact mul_le_mul_of_nonneg_right (hx i).2 (sub_nonneg.mpr (hmin _ hi))
      · simp only [y, ite_eq_right hi, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hx i).1 (sub_nonpos.mpr (hm a ha i hi))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hr, hy] at he
    linarith
  · have hz : r = 0 := by rw [← hs, not_nonempty_iff_eq_empty.mp h, card_empty]
    rw [hz, Nat.cast_zero] at hr
    have hx' : ∀ i, x i = 0 := fun i => (sum_eq_zero_iff_of_nonneg
      (fun j _ => (hx j).1)).mp hr i (mem_univ _)
    simp [y, not_nonempty_iff_eq_empty.mp h, hx']

theorem linear_permanent (M : Matrix I I ℝ) (i : I) :
    ∃ c : I → ℝ, ∀ x : I → ℝ, (M.updateRow i x).permanent = ∑ j, x j * c j := by
  let u (σ : Perm I) := ∏ k ∈ univ.erase i, M k (σ k)
  refine ⟨fun j => ∑ σ : Perm I with σ i = j, u σ, fun x => ?_⟩
  rw [← Matrix.permanent_transpose, Matrix.permanent,
    ← sum_fiberwise univ (fun σ : Perm I => σ i)]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro σ hσ
  rw [← mul_prod_erase _ _ (mem_univ i), Matrix.transpose_apply, Matrix.updateRow_self,
    (mem_filter.mp hσ).2]
  congr 1
  exact prod_congr rfl fun k hk => by
    rw [Matrix.transpose_apply, Matrix.updateRow_ne (mem_erase.mp hk).1]

theorem round_rows (M : Matrix I I ℝ) (r : I → ℕ)
    (hx : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) (hr : ∀ i, ∑ j, M i j = r i)
    (s : Finset I) :
    ∃ B : Matrix I I ℝ, M.permanent ≤ B.permanent ∧ (∀ i, ∑ j, B i j = r i) ∧
      (∀ i ∈ s, ∀ j, B i j = 0 ∨ B i j = 1) ∧ (∀ i ∉ s, B i = M i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M, le_rfl, hr, by simp, fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨B, hb, hbr, hbs, hout⟩ := ih
    obtain ⟨c, hc⟩ := linear_permanent B i
    obtain ⟨y, hy, hyr, he⟩ := round_linear c (B i) (r i)
      (by rw [hout i hi]; exact hx i) (hbr i)
    refine ⟨B.updateRow i y, hb.trans ?_, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [← hc (B i), ← hc y, Matrix.updateRow_eq_self] at he
      exact he
    · by_cases h : k = i
      · rw [h, Matrix.updateRow_self]
        exact hyr
      · rw [Matrix.updateRow_ne h]
        exact hbr k
    · by_cases h : k = i
      · rw [h, Matrix.updateRow_self]
        exact hy
      · rw [Matrix.updateRow_ne h]
        exact hbs k ((mem_insert.mp hk).resolve_left h)
    · rw [Matrix.updateRow_ne (fun h => hk (mem_insert.mpr (.inl h)))]
      exact hout k fun h => hk (mem_insert.mpr (.inr h))

omit [DecidableEq I] in
theorem row_sum (M : Matrix I I ℝ) (h : ∀ i j, M i j = 0 ∨ M i j = 1) (i : I) :
    ∑ j, M i j = #(rows M i) := by
  rw [rows, ← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  rcases h i j with h' | h' <;> simp [h']

/-- The entry cap one suffices when the row sums are integers. -/
theorem bregman_capped (M : Matrix I I ℝ) (r : I → ℕ)
    (hx : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) (hr : ∀ i, ∑ j, M i j = r i) :
    M.permanent ≤ ∏ i, (Nat.factorial (r i) : ℝ) ^ (1 / (r i : ℝ)) := by
  obtain ⟨B, hb, hbr, hbs, _⟩ := round_rows M r hx hr univ
  have h := fun i => hbs i (mem_univ i)
  have he : ∀ i, #(rows B i) = r i := by
    intro i
    exact_mod_cast ((row_sum B h i).symm.trans (hbr i))
  exact hb.trans (by simpa only [he] using bregman_minc B h)

theorem bregman_scaled (M : Matrix I I ℝ) (r : I → ℕ) {c : ℝ} (hc : 0 < c)
    (hx : ∀ i j, 0 ≤ M i j ∧ M i j ≤ c) (hr : ∀ i, ∑ j, M i j = c * r i) :
    M.permanent ≤ c ^ Fintype.card I * ∏ i, (Nat.factorial (r i) : ℝ) ^ (1 / (r i : ℝ)) := by
  have hb := bregman_capped (c⁻¹ • M) r (fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.mpr hc.le) (hx i j).1,
      (inv_mul_le_iff₀ hc).mpr (by simpa using (hx i j).2)⟩) (fun i => by
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, hr, inv_mul_cancel_left₀ hc.ne'])
  rw [Matrix.permanent_smul, inv_pow, inv_mul_le_iff₀ (pow_pos hc _)] at hb
  exact hb

end InterlacingAndEntropy.Entropy
