import AffineShiftedStrip.LiftedSchur

/-! Schur weights for a simultaneous replacement at every selected segment.
Only changed sites enter the ratios. The common scalar C accounts for all
unchanged occupied and free nonconstant sites. -/
namespace AffineShiftedStrip.LineFrame
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def c (q : ℕ) : ℝ := (Real.sqrt ((q:ℝ)+1))⁻¹

theorem c_pos (q : ℕ) : 0 < c q := by unfold c; positivity

theorem c_sq (q : ℕ) : (c q)^2 = ((q:ℝ)+1)⁻¹ := by
  rw [c,inv_pow,Real.sq_sqrt (by positivity)]

theorem uniform_entry {L : Type*} [Fintype L] {q : ℕ} (hl : Fintype.card L = q+1) (i : L) :
    uniform L i = (c q : ℂ) := by simp [uniform,c,hl]

/-- An active nonconstant site reads or writes one orthogonal label.
At a constant site its coefficient is c. -/
def coeff (q : ℕ) (active : Prop) [Decidable active] : ℝ := if active then 1 else c q

def site (a b : ℕ) (active : Prop) [Decidable active] : ℝ :=
  c a * (if active then c b else 1)

theorem coeff_pos (q : ℕ) (active : Prop) [Decidable active] : 0 < coeff q active := by
  unfold coeff
  split
  · exact one_pos
  · exact c_pos q

theorem site_pos (a b : ℕ) (active : Prop) [Decidable active] : 0 < site a b active := by
  unfold site
  split
  · exact mul_pos (c_pos _) (c_pos _)
  · exact c_pos a |>.trans_eq (mul_one _).symm

theorem site_ratio (a b : ℕ) (I S : Prop) [Decidable I] [Decidable S] {v : ℝ}
    (hv : 1 ≤ v) :
    v⁻¹ * coeff a S * coeff b I * (site b a S / site a b I) ≤
      (if I then 1 else (v*((b:ℝ)+1))⁻¹) := by
  have ha := c_pos a
  have hb := c_pos b
  have hv' : 0 < v := by linarith
  have step :
      coeff a S * coeff b I * (site b a S / site a b I) =
        if I then 1 else (c b)^2 := by
    unfold coeff site
    split_ifs <;> field_simp
  rw [mul_assoc v⁻¹, mul_assoc v⁻¹,step]
  split
  · simpa using inv_le_one_of_one_le₀ hv
  rw [c_sq,mul_inv]

variable {L : Type*} [Fintype L] [DecidableEq L]

def weight (C : ℝ) (a b : L → ℕ) (I : Finset L) :=
  C * ∏ i, site (a i) (b i) (i ∈ I)

theorem weight_pos {C : ℝ} (hc : 0 < C) (a b : L → ℕ) (I : Finset L) :
    0 < weight C a b I := mul_pos hc (prod_pos fun _ _ => site_pos _ _ _)

def budget (J : ℕ) (Ψ : ℂ) (v : L → ℝ) (b : L → ℕ) (I : Finset L) :=
  (((J:ℝ)+1)^Fintype.card L)⁻¹ * ‖Ψ‖ *
    ∏ i ∈ Iᶜ, (v i * ((b i:ℝ)+1))⁻¹

def liftEntry (J : ℕ) (Ψ : ℂ) (v : L → ℝ) (a b : L → ℕ) (I S : Finset L) :=
  Ψ * (↑((((J:ℝ)+1)^Fintype.card L)⁻¹ *
    ∏ i, (v i)⁻¹ * coeff (a i) (i ∈ S) * coeff (b i) (i ∈ I)) : ℂ)

theorem swap (J : ℕ) (Ψ : ℂ) (v : L → ℝ) (a b : L → ℕ) (I S : Finset L) :
    liftEntry J Ψ v a b I S = liftEntry J Ψ v b a S I := by
  unfold liftEntry
  simp only [mul_right_comm ((v _)⁻¹) (coeff (a _) _)]

theorem column_ratio (J : ℕ) (Ψ : ℂ) {v : L → ℝ} (hv : ∀ i, 1 ≤ v i)
    (a b : L → ℕ) (I S : Finset L) {C : ℝ} (hC : 0 < C) :
    ‖liftEntry J Ψ v a b I S‖ * (weight C b a S / weight C a b I) ≤
      budget J Ψ v b I := by
  have hv' (i : L) : 0 < v i := lt_of_lt_of_le one_pos (hv i)
  have he : 0 < ∏ i, (v i)⁻¹ * coeff (a i) (i ∈ S) * coeff (b i) (i ∈ I) :=
    prod_pos fun i _ =>
      mul_pos (mul_pos (inv_pos.mpr (hv' i)) (coeff_pos _ _)) (coeff_pos _ _)
  rw [liftEntry,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    weight,weight,mul_div_mul_left _ _ hC.ne',← prod_div_distrib,budget,
    ← mul_assoc (‖Ψ‖),mul_comm (‖Ψ‖),mul_assoc,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e : (∏ i, if i ∈ I then (1:ℝ) else (v i*((b i:ℝ)+1))⁻¹) =
      ∏ i ∈ Iᶜ, (v i*((b i:ℝ)+1))⁻¹ := by
    rw [prod_ite]
    simp [compl_eq_univ_sdiff,sdiff_eq_filter]
  rw [← e]
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (inv_pos.mpr (hv' i)).le (coeff_pos _ _).le) (coeff_pos _ _).le)
      (div_pos (site_pos _ _ _) (site_pos _ _ _)).le
  exact fun i _ => site_ratio (a i) (b i) (i ∈ I) (i ∈ S) (hv i)

theorem both_ratios (J : ℕ) (Ψ : ℂ) {v : L → ℝ} (hv : ∀ i, 1 ≤ v i)
    (a b : L → ℕ) (I S : Finset L) {C : ℝ} (hC : 0 < C) :
    ‖liftEntry J Ψ v a b I S‖ * (weight C b a S / weight C a b I) ≤ budget J Ψ v b I ∧
    ‖liftEntry J Ψ v a b I S‖ * (weight C a b I / weight C b a S) ≤ budget J Ψ v a S := by
  refine ⟨column_ratio J Ψ hv a b I S hC,?_⟩
  rw [swap]
  exact column_ratio J Ψ hv b a S I hC

end
end AffineShiftedStrip.LineFrame
