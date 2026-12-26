import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SparseSpectrum

theorem countMultisets (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) (h : Fintype.card ι ≤ k) :
    Fintype.card (Sym ι k) ≤ 2 ^ (2*k) := by
  rw [Sym.card_sym_eq_choose]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem quadraticMass {ι : Type} (s : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ s, w i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (w i)^2 := by
  simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℝ)) w

theorem compressedMoment {ι G : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G]
    (k : ℕ) (hs : Fintype.card ι ≤ k) (freq : Sym ι k → G)
    (w : Sym ι k → ℝ) (S A : ℝ) (ha : 0 ≤ A) (hp : 0 < k) (hs₀ : 0 ≤ S)
    (hm : ∑ i, w i = S^k)
    (he : ∑ j ∈ Finset.univ.image freq,
      (∑ i : Sym ι k with freq i = j, w i)^2 = A^(2*k)) : S ≤ 2*A := by
  have hc := Finset.card_image_le (s := (Finset.univ : Finset (Sym ι k))) (f := freq)
  rw [Finset.card_univ] at hc
  have hc' : (((Finset.univ.image freq).card : ℕ) : ℝ) ≤ (2:ℝ)^(2*k) := by
    exact_mod_cast hc.trans (countMultisets ι k hs)
  have h := quadraticMass (Finset.univ.image freq)
    (fun j => ∑ i : Sym ι k with freq i = j, w i)
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem freq hi) w,
    hm, he] at h
  apply (pow_le_pow_iff_left₀ hs₀ (by positivity : 0 ≤ 2*A) (by omega : 2*k ≠ 0)).mp
  rw [mul_pow, mul_comm 2 k, pow_mul]
  rw [mul_comm k 2]
  exact h.trans (mul_le_mul_of_nonneg_right hc' (by positivity))

theorem diagonalAbsorption (S A d e : ℝ) (p : ℕ)
    (ha : 0 ≤ A) (hd : 0 ≤ e) (hs : S ≤ 2*A)
    (hr : A^(p+1) ≤ A^p*d + e*S^p) (h : 0 ≤ S) (hd' : 0 ≤ d) :
    S ≤ 2 * (d + e*2^p) := by
  rcases ha.eq_or_lt with h0 | hp
  · rw [← h0] at hs
    have : 0 ≤ e*2^p := by positivity
    linarith
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hs p) hd
  rw [mul_pow] at he
  have hu : A ≤ d + e*2^p := by
    apply le_of_mul_le_mul_left _ (pow_pos hp p)
    rw [pow_succ] at hr
    linarith
  linarith

theorem cellCount {ι : Type} (s : Finset ι) (v : ι → ℝ)
    (u B : ℝ) (hu : 0 ≤ u) (hv : ∀ j ∈ s, u ≤ v j)
    (hb : ∑ j ∈ s, (v j)^2 ≤ B) : s.card * u^2 ≤ B := by
  calc
    _ = ∑ _j ∈ s, u^2 := by simp
    _ ≤ ∑ j ∈ s, (v j)^2 := Finset.sum_le_sum fun j hj =>
      pow_le_pow_left₀ hu (hv j hj) 2
    _ ≤ B := hb

theorem cellBound {ι : Type} (s : Finset ι) (v m : ι → ℝ)
    (u W T : ℝ) (hu : 0 ≤ u)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 2*u)
    (hs : ∑ i ∈ s, v i ≤ T) (hn : ∑ i ∈ s, m i ^ 2 ≤ W) :
    (∑ i ∈ s, v i * m i)^2 ≤ (2*u*T)*W := by
  have h : ∑ i ∈ s, v i ^ 2 ≤ 2*u*T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*u))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hv i hi).2 (hv i hi).1
  exact (s.sum_mul_sq_le_sq_mul_sq v m).trans
    (mul_le_mul h hn (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by
      exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h))

theorem layerTail (j : ℕ) (h : 5 ≤ j) :
    4 * (j+2) ≤ 5 * (j+1) := by omega

theorem zeroBudget (p l r : ℝ) (hp : p ≤ l) (hr : 4*l ≤ r) (hl : 0 ≤ l) :
    l-r+p ≤ -2*l ∧ l-r ≤ 0 := by constructor <;> linarith

theorem intermediate (t l p : ℝ) (h : 3*l ≤ p*t) (g : p*t ≤ 3*l+2*t)
    (u : 2*t ≤ l) : l - p*t/2 ≤ -p*t/6 ∧ -2*l+(p/2-1)*t ≤ -p*t/8 := by
  constructor <;> linarith

end SparseSpectrum

#print axioms SparseSpectrum.countMultisets
#print axioms SparseSpectrum.quadraticMass
#print axioms SparseSpectrum.compressedMoment
#print axioms SparseSpectrum.diagonalAbsorption
#print axioms SparseSpectrum.cellCount
#print axioms SparseSpectrum.cellBound
#print axioms SparseSpectrum.layerTail
#print axioms SparseSpectrum.zeroBudget
#print axioms SparseSpectrum.intermediate
