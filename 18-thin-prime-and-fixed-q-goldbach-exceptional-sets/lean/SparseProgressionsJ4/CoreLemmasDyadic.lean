module
public import SparseProgressionsJ4.CoreLemmasEnergy
public import SparseProgressionsJ4.Interfaces
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section

def decay : ℝ := (1/2:ℝ)^(1/5:ℝ)

theorem decayBounds : 0 < decay ∧ decay < 1 := by
  unfold decay
  exact ⟨by positivity, Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩

theorem dyadicRate {v : ℝ} (hv : 0 < v) (h : v ≤ 1) (i : ℕ) :
    rate (v/2^i) ≤ rate v * ((i:ℝ)+1) * decay^i := by
  have hl := Real.log_pos (show 1 < 3/v by rw [lt_div_iff₀ hv]; linarith)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ 3/v by rw [le_div_iff₀ hv]; linarith)
  have he : Real.log (3/(v/2^i)) = Real.log (3/v) + i * Real.log 2 := by
    rw [show (3:ℝ)/(v/2^i) = 3/v * 2^i by field_simp, Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
  have hb : Real.log (3/(v/2^i))^(4/5:ℝ) ≤ ((i:ℝ)+1) * Real.log (3/v)^(4/5:ℝ) := by
    rw [he]
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht : Real.log (3/v) + i * Real.log 2 ≤ ((i:ℝ)+1) * Real.log (3/v) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg i)]
    apply (Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 4/5)).trans
    rw [Real.mul_rpow (by positivity) hl.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (i:ℝ)+1 by simp) (show (4/5:ℝ) ≤ 1 by norm_num)
  have e : (v/2^i)^(1/5:ℝ) = v^(1/5:ℝ) * decay^i := by
    rw [show v/2^i = v*(1/2:ℝ)^i by simp [div_eq_mul_inv], Real.mul_rpow hv.le (by positivity),
      decay, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
      mul_comm (i:ℝ)]
  rw [rate, rate, e]
  apply (mul_le_mul_of_nonneg_left hb (by have := decayBounds.1; positivity :
    0 ≤ v^(1/5:ℝ)*decay^i)).trans
  exact le_of_eq (by ring)

theorem weightedGeom (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∑ i ∈ Finset.range n, ((i:ℝ)+1)*r^i ≤ 1/(1-r)^2 := by
  have e : (∑ i ∈ Finset.range n, ((i:ℝ)+1)*r^i)*(1-r)^2 +
      r^n * (1+n*(1-r)) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ r n, Nat.cast_succ]
      linarith
  rw [le_div_iff₀ (by have := sub_pos.mpr hr'; positivity)]
  have := sub_pos.mpr hr'
  linarith [show 0 ≤ r^n * (1+n*(1-r)) by positivity]

theorem collect {β : Type} (s : Finset β) (bin : β → ℕ) (x : β → ℝ)
    {v C : ℝ} (hv : 0 < v) (h : v ≤ 1) (hc : 0 ≤ C) (bands : BandInput s bin x v C) :
    ∑ j ∈ s, x j^2 ≤ C * rate v / (1-decay)^2 := by
  let n := s.sup bin + 1
  have cover : ∀ j ∈ s, bin j ∈ Finset.range n :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  rw [← Finset.sum_fiberwise_of_maps_to cover]
  have hl := Real.log_pos (show 1 < 3/v by rw [lt_div_iff₀ hv]; linarith)
  have hp : 0 ≤ C * rate v := by unfold rate; positivity
  apply le_trans _ (show C * rate v * (∑ i ∈ Finset.range n, ((i:ℝ)+1)*decay^i) ≤ _ from by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
      (weightedGeom n decayBounds.1 decayBounds.2) hp)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (bands.band i).trans ((mul_le_mul_of_nonneg_left (dyadicRate hv h i) hc).trans
    (le_of_eq (by ring)))

end
end SparseProgressionsJ4
