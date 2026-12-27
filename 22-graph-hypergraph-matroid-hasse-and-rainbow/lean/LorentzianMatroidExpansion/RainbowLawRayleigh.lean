module
public import LorentzianMatroidExpansion.RainbowLaw

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.RainbowLaw
open Finset hiding diag
open Capacity

variable {C E : Type} [Fintype E] [DecidableEq C] (c : E → C) (w x : Vec E)

theorem eval_scale (p : Table E) (a : ℝ) (n : ℕ) :
    eval (fun t => a * p t) n x = a * eval p n x := by
  simp only [eval, diag, mix_scale, mul_div_assoc]

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (b : C) :
    0 ≤ mass c w x b := sum_nonneg fun i _ => mul_nonneg (hx i) (hw i)

theorem first (B : Finset C) (i : E) :
    eval (slot (rows c w B) i) (B.card-1) x =
      (if c i ∈ B then w i else 0) * ∏ b ∈ B.erase (c i), mass c w x b := by
  rw [slot_rows, eval_scale]
  by_cases hi : c i ∈ B
  · rw [← card_erase_of_mem hi, value]
  simp [hi]

theorem second (B : Finset C) (i j : E) :
    eval (slot (slot (rows c w B) i) j) (B.card-2) x =
      (if c i ∈ B then w i else 0) * (if c j ∈ B.erase (c i) then w j else 0) *
        ∏ b ∈ (B.erase (c i)).erase (c j), mass c w x b := by
  rw [slot_rows]
  change eval (fun t => _ * slot (rows c w (B.erase (c i))) j t) _ x = _
  rw [eval_scale]
  by_cases hi : c i ∈ B
  · rw [show B.card-2 = (B.erase (c i)).card-1 by rw [card_erase_of_mem hi]; omega,
      first, mul_assoc]
  simp [hi]

/-- The full Rayleigh difference. Distinct colors give equality. -/
theorem difference (B : Finset C) (i j : E) :
    eval (slot (rows c w B) i) (B.card-1) x * eval (slot (rows c w B) j) (B.card-1) x -
      eval (slot (slot (rows c w B) i) j) (B.card-2) x * eval (rows c w B) B.card x =
    if c i = c j ∧ c i ∈ B then
      w i * w j * (∏ b ∈ B.erase (c i), mass c w x b)^2 else 0 := by
  rw [first, first, second, value]
  by_cases hi : c i ∈ B
  · by_cases h : c i = c j
    · rw [← h]
      simp [hi]
      ring
    by_cases hj : c j ∈ B
    · have hk : c i ∈ B.erase (c j) := mem_erase.mpr ⟨h, hi⟩
      have hl : c j ∈ B.erase (c i) := mem_erase.mpr ⟨Ne.symm h, hj⟩
      rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left hl, ite_eq_right (fun e => h e.1),
        ← mul_prod_erase B _ hi, ← mul_prod_erase _ _ hk, erase_right_comm]
      ring
    simp [hj, h]
  simp [hi]

theorem rayleigh (B : Finset C) (hw : ∀ i, 0 ≤ w i) (i j : E) :
    eval (slot (slot (rows c w B) i) j) (B.card-2) x * eval (rows c w B) B.card x ≤
      eval (slot (rows c w B) i) (B.card-1) x * eval (slot (rows c w B) j) (B.card-1) x := by
  rw [← sub_nonneg, difference]
  split
  · exact mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  exact le_rfl

/-- With a positive partition function, the weighted factorial covariance is the
negative of the scaled Rayleigh difference. -/
theorem factorial_covariance (B : Finset C) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hz : 0 < eval (rows c w B) B.card x) (i j : E) :
    let f := rows c w B
    let Z := eval f B.card x
    x i * x j * eval (slot (slot f i) j) (B.card-2) x / Z -
      (x i * eval (slot f i) (B.card-1) x / Z) * (x j * eval (slot f j) (B.card-1) x / Z) ≤ 0 := by
  dsimp
  rw [sub_nonpos, div_mul_div_comm, div_le_div_iff₀ hz (mul_pos hz hz)]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rayleigh c w x B hw i j) (mul_nonneg (hx i) (hx j))) hz.le
  linarith only [h]

end LorentzianMatroidExpansion.RainbowLaw
