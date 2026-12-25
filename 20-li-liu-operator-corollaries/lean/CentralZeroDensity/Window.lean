module

public import Mathlib

@[expose] public section

namespace CentralZeroDensity
noncomputable section

abbrev Torus := AddCircle (1:ℝ)

theorem torus_L1 {f : Torus → ℂ} (hf : Continuous f) :
    MeasureTheory.Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def dirSq (k : ℕ) (z : Torus) : ℝ :=
  ‖∑ i ∈ Finset.Ico (0:ℤ) k, fourier i z‖ ^ 2

theorem norm_expand {ι : Type} (s : Finset ι) (u : ι → ℂ) :
    (↑(‖∑ i ∈ s, u i‖ ^ 2) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, u i * starRingEnd ℂ (u j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem dir_expand (k : ℕ) :
    (fun z : Torus => (dirSq k z : ℂ)) =
    ∑ i ∈ Finset.Ico (0:ℤ) k, ∑ j ∈ Finset.Ico (0:ℤ) k,
      (fun z : Torus => fourier (i-j) z) := by
  funext z
  unfold dirSq
  rw [norm_expand]
  simp only [Finset.sum_apply, sub_eq_add_neg, fourier_add, fourier_neg]

theorem diagonal_count (k : ℕ) (l : ℤ) :
    (∑ i ∈ Finset.Ico (0:ℤ) k, ∑ j ∈ Finset.Ico (0:ℤ) k,
      (if l = i-j then (1:ℂ) else 0)) = (((k:ℤ) - |l|).toNat : ℂ) := by
  have hs : (Finset.Ico (0:ℤ) k).filter (fun i => i-l ∈ Finset.Ico (0:ℤ) k) =
      Finset.Ico (max 0 l) (min (k:ℤ) (k+l)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  simp_rw [show ∀ i j : ℤ, l = i-j ↔ j = i-l from fun i j => by omega,
    Finset.sum_ite_eq', Finset.sum_boole, hs, Int.card_Ico]
  have he : min (k:ℤ) (k+l) - max 0 l = (k:ℤ) - |l| := by
    rcases le_total 0 l with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  rw [he]

theorem dir_coeff (k : ℕ) (l : ℤ) :
    fourierCoeff (fun z : Torus => (dirSq k z : ℂ)) l =
      (((k:ℤ) - |l|).toNat : ℂ) := by
  rw [dir_expand, fourierCoeff.sum _ _ (fun i _ => MeasureTheory.integrable_finsetSum' _ (fun j _ => torus_L1 (by fun_prop)))]
  simp only [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (diagonal_count k l)
  rw [fourierCoeff.sum _ _ (fun j _ => torus_L1 (by fun_prop))]
  simp only [Finset.sum_apply, fourierCoeff_fourier, Pi.single_apply]

def kernel (X ρ : ℝ) (k : ℕ) (z : Torus) : ℝ :=
  ((1-ρ)/X) * dirSq k z + (ρ/X) * dirSq (k+1) z

theorem kernel_nonneg {X ρ : ℝ} (hx : 0 < X) (ha : 0 ≤ ρ) (hb : ρ ≤ 1)
    (k : ℕ) (z : Torus) : 0 ≤ kernel X ρ k z := by
  have : 0 ≤ 1-ρ := by linarith
  unfold kernel dirSq
  positivity

theorem interp {X ρ : ℝ} (hx : 0 < X) (ha : 0 ≤ ρ) (hb : ρ ≤ 1)
    (k : ℕ) (l : ℤ) :
    ((1-ρ)/X) * (((k:ℤ)-|l|).toNat : ℝ) + (ρ/X) * (((↑(k+1):ℤ)-|l|).toNat : ℝ) =
      max (((k:ℝ)+ρ)/X - |(l:ℝ)|/X) 0 := by
  by_cases h : |l| ≤ (k:ℤ)
  · have ht : |(l:ℝ)| ≤ k := by exact_mod_cast h
    have he (j : ℕ) (hj : |l| ≤ (j:ℤ)) : (((j:ℤ)-|l|).toNat : ℝ) = (j:ℝ)-|(l:ℝ)| := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hj)
    rw [he k h, he (k+1) (by omega), ← sub_div, max_eq_left (div_nonneg (by linarith) hx.le)]
    push_cast
    ring
  · have ht : (k:ℝ)+1 ≤ |(l:ℝ)| := by exact_mod_cast (show (k:ℤ)+1 ≤ |l| by omega)
    rw [show ((k:ℤ)-|l|).toNat = 0 by omega,
      show ((↑(k+1):ℤ)-|l|).toNat = 0 by omega, ← sub_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)]
    simp

theorem kernel_coeff {X ρ : ℝ} (hx : 0 < X) (ha : 0 ≤ ρ) (hb : ρ ≤ 1)
    (k : ℕ) (l : ℤ) :
    fourierCoeff (fun z : Torus => (kernel X ρ k z : ℂ)) l =
      (↑(max (((k:ℝ)+ρ)/X - |(l:ℝ)|/X) 0) : ℂ) := by
  rw [← interp hx ha hb k l]
  have hc (a : ℝ) (m : ℕ) := torus_L1
    (f := fun z => (a:ℂ) * (dirSq m z : ℂ)) (by unfold dirSq; fun_prop)
  have hh := congrFun (fourierCoeff.add (hc ((1-ρ)/X) k) (hc (ρ/X) (k+1))) l
  simp only [Pi.add_apply, fourierCoeff.const_mul, dir_coeff] at hh
  convert hh using 2
  · funext z
    simp only [Pi.add_apply, kernel, Complex.ofReal_add, Complex.ofReal_mul]
  · push_cast
    rfl

def win (X h : ℝ) (i : ℤ) := Set.Ioc ((i:ℝ)/X - h) ((i:ℝ)/X)

theorem overlap {X : ℝ} (hx : 0 < X) (h : ℝ) (i j : ℤ) :
    MeasureTheory.volume.real (win X h i ∩ win X h j) =
      max (h - |((j-i:ℤ):ℝ)|/X) 0 := by
  rw [win, win, Set.Ioc_inter_Ioc, Real.volume_real_Ioc, Int.cast_sub]
  congr 1
  rcases le_total (i:ℝ) j with p|p
  · have hq := div_le_div_of_nonneg_right p hx.le
    rw [min_eq_left hq, max_eq_right (sub_le_sub_right hq h), abs_of_nonneg (by linarith)]
    ring
  · have hq := div_le_div_of_nonneg_right p hx.le
    rw [min_eq_right hq, max_eq_left (sub_le_sub_right hq h), abs_of_nonpos (by linarith)]
    ring

theorem gram {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (s : Finset ℤ) (u : ℤ → Ω → ℂ) (w : Ω → ℂ)
    (hi : ∀ i j, MeasureTheory.Integrable
      (fun z => u i z * starRingEnd ℂ (u j z) * w z) μ) :
    (∫ z, (↑(‖∑ i ∈ s, u i z‖ ^ 2) : ℂ) * w z ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, ∫ z, u i z * starRingEnd ℂ (u j z) * w z ∂μ := by
  simp_rw [norm_expand, Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum s
    (fun i _ => MeasureTheory.integrable_finsetSum s fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => MeasureTheory.integral_finsetSum s fun j _ => hi i j

theorem win_pair (X h : ℝ) (i j : ℤ) (c d : ℂ) :
    (fun x => (win X h i).indicator (fun _ => c) x *
      starRingEnd ℂ ((win X h j).indicator (fun _ => d) x) * 1) =
    (win X h i ∩ win X h j).indicator (fun _ => c * starRingEnd ℂ d) := by
  funext x
  by_cases a : x ∈ win X h i <;> by_cases b : x ∈ win X h j <;>
    simp [Set.indicator, a, b]

theorem phase_pair (i j : ℤ) (c d : ℂ) (z : Torus) :
    c * fourier i z * starRingEnd ℂ (d * fourier j z) =
      c * starRingEnd ℂ d * fourier (-(j-i)) z := by
  rw [neg_sub, sub_eq_add_neg, fourier_add, fourier_neg, map_mul]
  ring

theorem moving_window {X ρ h : ℝ} (hx : 0 < X) (ha : 0 ≤ ρ) (hb : ρ ≤ 1)
    (k : ℕ) (hh : X*h = k+ρ) (s : Finset ℤ) (b : ℤ → ℂ) :
    (∫ x : ℝ, (↑(‖∑ i ∈ s, (win X h i).indicator (fun _ => b i) x‖ ^ 2) : ℂ)) =
    ∫ z : Torus, (↑(‖∑ i ∈ s, b i * fourier i z‖ ^ 2) : ℂ) * kernel X ρ k z
      ∂AddCircle.haarAddCircle := by
  have left := gram MeasureTheory.volume s
    (fun i => (win X h i).indicator (fun _ => b i)) (fun _ => 1) (by
      intro i j
      rw [win_pair]
      unfold win
      rw [Set.Ioc_inter_Ioc, MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
      exact MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  simp only [mul_one] at left
  rw [left, gram AddCircle.haarAddCircle s (fun i z => b i * fourier i z)
    (fun z => (kernel X ρ k z : ℂ)) (by
      intro i j
      apply torus_L1
      unfold kernel dirSq
      fun_prop)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := win_pair X h i j (b i) (b j)
  simp only [mul_one] at he
  rw [he, MeasureTheory.integral_indicator_const _
    (show MeasurableSet (win X h i ∩ win X h j) from measurableSet_Ioc.inter measurableSet_Ioc),
    overlap hx]
  simp_rw [phase_pair, mul_assoc (b i * starRingEnd ℂ (b j))]
  rw [MeasureTheory.integral_const_mul]
  have hk := kernel_coeff hx ha hb k (j-i)
  simp only [fourierCoeff, smul_eq_mul] at hk
  rw [hk, ← hh, mul_div_cancel_left₀ _ hx.ne', Complex.real_smul]
  ring

theorem kernel_mass {X ρ : ℝ} (hx : 0 < X) (ha : 0 ≤ ρ) (hb : ρ ≤ 1) (k : ℕ) :
    (∫ z : Torus, (kernel X ρ k z : ℂ) ∂AddCircle.haarAddCircle) = ↑(((k:ℝ)+ρ)/X) := by
  simpa only [fourierCoeff, neg_zero, fourier_zero, one_smul, Int.cast_zero, abs_zero,
    zero_div, sub_zero, max_eq_left (show 0 ≤ ((k:ℝ)+ρ)/X by positivity)] using
    kernel_coeff hx ha hb k 0

#print axioms torus_L1
#print axioms norm_expand
#print axioms dir_expand
#print axioms diagonal_count
#print axioms dir_coeff
#print axioms kernel_nonneg
#print axioms interp
#print axioms kernel_coeff
#print axioms overlap
#print axioms gram
#print axioms win_pair
#print axioms phase_pair
#print axioms moving_window
#print axioms kernel_mass

end
end CentralZeroDensity
