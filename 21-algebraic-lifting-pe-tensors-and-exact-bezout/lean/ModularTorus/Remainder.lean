import ModularTorus.Cover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ModularTorus
open Finset
open scoped Classical

def loss (b n : ℕ) : ℝ := (n : ℝ) * ((b : ℝ) - n)

theorem merge (b x y : ℕ) (hb : 0 < b) (hx : x ≤ b) :
    loss b ((x + y) % b) ≤ loss b x + loss b (y % b) := by
  rw [← Nat.add_mod_mod]
  have hy := Nat.mod_lt y hb
  by_cases h : x + y % b < b
  · rw [Nat.mod_eq_of_lt h]
    unfold loss
    push_cast
    nlinarith only [show (0 : ℝ) ≤ (x : ℝ) * (y % b : ℕ) by positivity]
  · have hc : b ≤ x + y % b := le_of_not_gt h
    rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (show x + y % b - b < b by omega)]
    unfold loss
    rw [Nat.cast_sub hc, Nat.cast_add]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hx : (x : ℝ) ≤ b))
      (sub_nonneg.mpr (Nat.cast_le.mpr hy.le : ((y % b : ℕ) : ℝ) ≤ b))]

theorem load_loss {Q : Type} (f : Q → ℕ) (b : ℕ) (hb : 0 < b) (h : ∀ c, f c ≤ b)
    (s : Finset Q) : loss b ((∑ c ∈ s, f c) % b) ≤ ∑ c ∈ s, loss b (f c) := by
  induction s using Finset.induction_on with
  | empty => simp [loss]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (merge b _ _ hb (h a)).trans (add_le_add le_rfl ih)

variable {Q S G I : Type} [Fintype Q] [Fintype S] [CommGroup Q] [CommGroup G]

def budget (k n b : ℕ) : ℝ :=
  (n : ℝ) * ((k * b - n : ℕ) : ℝ) - (k : ℝ) * loss b (n % b)

theorem remainder_energy (y : S → Q) (b : ℕ) (hb : 0 < b) (h : ∀ c, load y c ≤ b) :
    ∑ χ ∈ (univ : Finset (Dual Q)).erase 0, ‖wave y χ‖ ^ 2 ≤
      budget (Fintype.card Q) (Fintype.card S) b := by
  have he : ∑ χ : Dual Q, ‖wave y χ‖ ^ 2 =
      (Fintype.card Q : ℝ) * ∑ c, (load y c : ℝ) ^ 2 := by
    simp_rw [regroup]
    exact parseval _
  rw [← add_sum_erase _ _ (mem_univ (0 : Dual Q)), zeroWave, Complex.norm_natCast] at he
  have hc := load_loss _ _ hb h univ
  unfold loss at hc
  simp only [mul_sub, ← sq, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, total] at hc
  unfold budget loss
  rw [Nat.cast_sub (capacity y b h), Nat.cast_mul]
  linarith only [he, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card Q))]

variable [Fintype G] [DecidableEq G]

theorem corrected_band (x : S → G) (T : G →* G) {b : ℕ} (hb : 0 < b)
    (h : ∀ c, load (label x T) c ≤ b) :
    ∑ χ ∈ band T, ‖wave x χ‖ ^ 2 ≤ budget (index T) (Fintype.card S) b := by
  rw [band, sum_image (liftInj _ (QuotientGroup.mk'_surjective T.range)).injOn]
  exact remainder_energy (label x T) b hb h

theorem fractional_cover [Fintype I] (x : S → G) (hx : Function.Injective x)
    (T : I → G →* G) (b : I → ℕ) (hb : ∀ i, 0 < b i)
    (h : ∀ i c, load (label x (T i)) c ≤ b i)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (l : ℝ)
    (hc : ∀ χ : Dual G, χ ≠ 0 → l ≤ ∑ i, if χ ∈ band (T i) then w i else 0) :
    l * ((Fintype.card S : ℝ) * ((Fintype.card G : ℝ) - Fintype.card S)) ≤
      ∑ i, w i * budget (index (T i)) (Fintype.card S) (b i) := by
  rw [← fullMoment x hx, mul_sum]
  calc
    _ ≤ ∑ χ : Dual G, ∑ i, if χ ∈ band (T i) then w i * ‖wave x χ‖ ^ 2 else 0 := by
      refine le_trans (b := ∑ χ ∈ univ.erase (0 : Dual G), ∑ i,
        if χ ∈ band (T i) then w i * ‖wave x χ‖ ^ 2 else 0) ?_ ?_
      · apply sum_le_sum
        intro χ hχ
        have e := mul_le_mul_of_nonneg_right (hc χ (mem_erase.mp hχ).1)
          (sq_nonneg ‖wave x χ‖)
        simpa only [sum_mul, ite_mul, zero_mul] using e
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun χ _ _ =>
          sum_nonneg fun i _ => ite_nonneg (mul_nonneg (hw _) (sq_nonneg _)) le_rfl
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [sum_ite_mem, univ_inter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (corrected_band x _ (hb i) (h i)) (hw i)

end ModularTorus
