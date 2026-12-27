import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- Average on the canonical representatives of a cyclic coordinate. -/
def meanR (n : ℕ) (f : ℕ → ℚ) : ℚ := (∑ i ∈ Finset.range n, f i) / n

def bitR (b : Bool) : ℚ := if b then 1 else 0

def charge (a d : ℚ) : ℚ := max 0 (a - d) / (1 - d)

def boost (a d : ℚ) : ℚ := 1 / (1 - min a d)

/-- On an empty bad set the first coefficient is immaterial. -/
def tilt (a d : ℚ) (b : Bool) : ℚ :=
  if b then charge a d / a else boost a d

variable {a d : ℚ} {n : ℕ} {f g : ℕ → ℚ}

theorem mean_mono (h : ∀ i < n, f i ≤ g i) : meanR n f ≤ meanR n g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)) (by positivity)

theorem mean_nonneg (h : ∀ i < n, 0 ≤ f i) : 0 ≤ meanR n f :=
  div_nonneg (Finset.sum_nonneg fun i hi => h i (Finset.mem_range.mp hi)) (by positivity)

theorem mean_const (hn : 0 < n) (c : ℚ) : meanR n (fun _ => c) = c := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  simp [meanR, mul_comm, hn']

theorem mean_mul (n : ℕ) (c : ℚ) (g : ℕ → ℚ) :
    meanR n (fun i => c * g i) = c * meanR n g := by
  rw [meanR, meanR, ← Finset.mul_sum, mul_div_assoc]

theorem mean_add (n : ℕ) (f g : ℕ → ℚ) :
    meanR n (fun i => f i + g i) = meanR n f + meanR n g := by
  simp only [meanR, Finset.sum_add_distrib, add_div]

theorem mean_sub (n : ℕ) (f g : ℕ → ℚ) :
    meanR n (fun i => f i - g i) = meanR n f - meanR n g := by
  simp only [meanR, Finset.sum_sub_distrib, sub_div]

theorem mean_sum {ι : Type} (n : ℕ) (s : Finset ι) (F : ι → ℕ → ℚ) :
    meanR n (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, meanR n (F i) := by
  simp only [meanR, Finset.sum_div]
  rw [Finset.sum_comm]

theorem bit_bounds (b : Bool) : 0 ≤ bitR b ∧ bitR b ≤ 1 := by
  cases b <;> norm_num [bitR]

theorem charge_le (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    charge a d ≤ a := by
  rw [charge, div_le_iff₀ (by linarith : 0 < 1 - d)]
  exact max_le (mul_nonneg ha (by linarith)) (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha') hd])

theorem charge_second (hd : 0 < d) (hd' : d ≤ 1/2) (x : ℚ) :
    charge x d ≤ 1 / (4 * d * (1 - d)) * x ^ 2 := by
  have h : 0 < 1 - d := by linarith
  rw [charge, div_le_iff₀ h]
  have eq : 1 / (4 * d * (1 - d)) * x ^ 2 * (1 - d) = x ^ 2 / (4 * d) := by
    field_simp
  rw [eq, le_div_iff₀ (by positivity : 0 < 4 * d), max_mul_of_nonneg _ _ (by positivity)]
  exact max_le (by simp [sq_nonneg]) (by nlinarith only [sq_nonneg (x - 2 * d)])

theorem tilt_bounds (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (b : Bool) : 0 ≤ tilt a d b ∧ tilt a d b ≤ boost a d ∧ boost a d ≤ 1 / (1 - d) := by
  have hp : 0 < 1 - d := by linarith
  have hm : 0 < 1 - min a d := hp.trans_le (sub_le_sub_left (min_le_right _ _) _)
  have hb : 1 ≤ boost a d := (le_div_iff₀ hm).mpr (by linarith [le_min ha hd])
  have hu : boost a d ≤ 1 / (1 - d) :=
    one_div_le_one_div_of_le hp (sub_le_sub_left (min_le_right _ _) _)
  cases b
  · exact ⟨le_trans zero_le_one hb, le_rfl, hu⟩
  · change 0 ≤ charge a d / a ∧ charge a d / a ≤ boost a d ∧ _
    refine ⟨div_nonneg (div_nonneg (le_max_left _ _) hp.le) ha, ?_, hu⟩
    exact le_trans (div_le_one_of_le₀ (charge_le ha ha' hd hd') ha) hb

theorem tilt_bad (ha : 0 ≤ a) (hd : 0 ≤ d) :
    charge a d / a * a = charge a d := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [charge, max_eq_left (neg_nonpos.mpr hd)]
  · exact div_mul_cancel₀ _ h.ne'

theorem tilt_total (hd' : d ≤ 1/2) (a : ℚ) :
    charge a d + boost a d * (1 - a) = 1 := by
  have hp : 0 < 1 - d := by linarith
  unfold charge boost
  rcases le_total a d with h | h
  · have ht : 0 < 1 - a := by linarith
    rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    field_simp
    ring

theorem fibre_bad {b : ℕ → Bool} (h : meanR n (fun i => bitR (b i)) = a)
    (ha : 0 ≤ a) (hd : 0 ≤ d) :
    meanR n (fun i => tilt a d (b i) * bitR (b i)) = charge a d := by
  have hi (i : ℕ) : tilt a d (b i) * bitR (b i) = charge a d / a * bitR (b i) := by
    cases b i <;> simp [tilt, bitR]
  simp_rw [hi]
  rw [mean_mul, h, tilt_bad ha hd]

theorem fibre_total {b : ℕ → Bool} (hn : 0 < n) (h : meanR n (fun i => bitR (b i)) = a)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    meanR n (fun i => tilt a d (b i)) = 1 := by
  have hi (i : ℕ) : tilt a d (b i) =
      charge a d / a * bitR (b i) + boost a d * (1 - bitR (b i)) := by
    cases b i <;> simp [tilt, bitR]
  simp_rw [hi]
  rw [mean_add, mean_mul, mean_mul, mean_sub, h, mean_const hn, tilt_bad ha hd, tilt_total hd']

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.mean_mono
#print axioms OddCoveringSystemsDistortion.mean_nonneg
#print axioms OddCoveringSystemsDistortion.mean_const
#print axioms OddCoveringSystemsDistortion.mean_mul
#print axioms OddCoveringSystemsDistortion.mean_add
#print axioms OddCoveringSystemsDistortion.mean_sub
#print axioms OddCoveringSystemsDistortion.mean_sum
#print axioms OddCoveringSystemsDistortion.bit_bounds
#print axioms OddCoveringSystemsDistortion.charge_le
#print axioms OddCoveringSystemsDistortion.charge_second
#print axioms OddCoveringSystemsDistortion.tilt_bounds
#print axioms OddCoveringSystemsDistortion.tilt_bad
#print axioms OddCoveringSystemsDistortion.tilt_total
#print axioms OddCoveringSystemsDistortion.fibre_bad
#print axioms OddCoveringSystemsDistortion.fibre_total
