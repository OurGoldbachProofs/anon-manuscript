import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.JointTailBound

/-- Union bound without any independence hypothesis. -/
theorem surviving_mass {ι : Type} (s : Finset ι) (a b f : ι → ℚ)
    (ha : (∑ i ∈ s, a i) ≤ 1947/10000)
    (hb : (∑ i ∈ s, b i) ≤ 1847/2310)
    (cap : ∀ i ∈ s, f i ≤ a i + b i) :
    13243/2310000 ≤ 1 - ∑ i ∈ s, f i := by
  have h := Finset.sum_le_sum cap
  rw [Finset.sum_add_distrib] at h
  linarith only [ha,hb,h]

theorem exact_tail_constants :
    (1:ℚ)/6 + 1/48 + (27/16)*(1/625 + 1/375) = 1947/10000 ∧
    (1:ℚ)/2 + 1/6 + 1/20 + 1/42 + 1/110 + 1/20 = 1847/2310 ∧
    (1:ℚ)/200 < 13243/2310000 := by norm_num

theorem gl_two_lower (q : ℚ) (h : 3 ≤ q) :
    16*q^4 ≤ 27*(q^2-1)*(q^2-q) := by
  have he : 27*(q^2-1)*(q^2-q)-16*q^4 =
      q*(q-3)*(11*q^2+6*q-9) := by ring
  have hp : 0 ≤ q := by linarith
  have hs : 0 ≤ 11*q^2+6*q-9 := by nlinarith only [h,sq_nonneg q]
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg hp (by linarith)) hs

theorem witness_discriminants :
    (2:ℤ)^2 - 4*23 = -88 ∧
    (∀ x : ZMod 3, x^2 ≠ -88) ∧
    (∀ x : ZMod 5, x^2 ≠ -88) ∧
    (∀ x : ZMod 7, x^2 ≠ -88) := by
  decide

theorem small_torsion :
    (∀ x : ZMod 3, x^3 - 16*x + 16 ≠ 0) ∧ 4*16^3-27*16^2 = 256*37 := by
  decide

/-- Real Fourier coordinates, using an orthogonal matrix as input. -/
theorem parseval {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → κ → ℝ) (e : κ → ℝ) (h : ℝ)
    (orth : ∀ j k, ∑ i, A i j * A i k = if j = k then h else 0) :
    ∑ i, (∑ j, A i j * e j)^2 = h * ∑ j, (e j)^2 := by
  have aux (i : ι) : (∑ j, A i j * e j)^2 =
      ∑ j, ∑ k, A i j * A i k * (e j * e k) := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [aux]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, orth, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sq]

theorem exceptional_patterns {ι : Type} (s bad : Finset ι) (e : ι → ℝ)
    (T B : ℝ) (hT : 0 < T) (sub : bad ⊆ s)
    (low : ∀ i ∈ bad, T ≤ |e i|) (high : (∑ i ∈ s, (e i)^2) ≤ B) :
    (bad.card : ℝ) ≤ B / T^2 := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _i ∈ bad, T^2 := by simp
    _ ≤ ∑ i ∈ bad, e i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [sq_abs] using pow_le_pow_left₀ hT.le (low i hi) 2
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans high

theorem two_budgets (δ η β : ℚ) (hd : 0 < δ) (he : η ≤ δ/8) (hb : β ≤ δ/8) :
    (1-δ) + 2*η + 2*β - 1 ≤ -δ/2 ∧
    (1/2-δ) + η + β - 1/2 < 0 := by
  constructor <;> linarith

theorem cyclic_cut (β : ℚ) :
    1/2 + β + (1-β)/3 = 5/6+2*β/3 ∧
    3/2 - 2*((1-β)/3) = 5/6+2*β/3 := by
  constructor <;> ring

theorem order_cut (k d g : ℚ) (hk : 0 < k)
    (h : 2*g*(d/2+1) < k) : 1/2 + g/k*(d/2+1) < 1 := by
  rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt', div_lt_iff₀ hk]
  linarith

end HigherGenusFrobenius.JointTailBound
