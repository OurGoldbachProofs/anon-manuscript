module

public import GRHApex.PrefixFarey
public import GRHApplications.Fourier
public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.MV
noncomputable section
open GRHPillars GRHPillars.Ar GRHApplications GRHApex.Full Finset

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Finite Fourier inversion, before estimating either half of the spectrum. -/
theorem fourier_identity (hχ : χ.IsPrimitive) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ h ∈ range q, χ⁻¹ h * GRHApex.Full.linearSum N ((h:ℝ) / q) := by
  have he (n : ℕ) : χ n * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ h ∈ range q, χ⁻¹ h * phase (n * ((h:ℝ)/q)) := by
    simp_rw [phase_eq (q := q)]
    rw [sum_range_zmod (q := q) (fun a => χ⁻¹ a * ZMod.stdAddChar ((n : ZMod q) * a))]
    simpa only [gaussSum, inv_inv, AddChar.mulShift_apply] using
      (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod q)).symm
  rw [sum_mul]
  simp_rw [he, GRHApex.Full.linearSum, GRHApex.Full.block, mul_sum]
  exact sum_comm

def halfSum (χ : DirichletCharacter ℂ q) (N H : ℕ) (s : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 H, χ h * GRHApex.Full.linearSum N (h * (s / q))

omit [NeZero q] in
theorem halves (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ h ∈ range q, χ h * GRHApex.Full.linearSum N ((h:ℝ) / q)) =
      halfSum χ N (q/2) 1 + χ (-1) * halfSum χ N ((q-1)/2) (-1) := by
  let f (h : ℕ) := χ h * GRHApex.Full.linearSum N ((h:ℝ) / q)
  have h0 : f 0 = 0 := by
    have hu : ¬ IsUnit ((0:ℕ) : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime,Nat.coprime_zero_left]
      omega
    unfold f
    rw [MulChar.map_nonunit _ hu, zero_mul]
  have he : range q = insert 0 (Icc 1 (q/2) ∪ Icc (q/2+1) (q-1)) := by
    ext n
    simp only [mem_range,mem_insert,mem_union,mem_Icc]
    omega
  change ∑ h ∈ range q, f h = _
  rw [he,sum_insert (by simp),h0,zero_add,sum_union (by
    rw [disjoint_left]
    simp only [mem_Icc]
    omega), halfSum,halfSum,mul_sum]
  congr 1
  · simp [f, div_eq_mul_inv]
  · refine sum_nbij' (fun n => q-n) (fun n => q-n) ?_ ?_ ?_ ?_ ?_
    all_goals try simp only [mem_Icc]; omega
    intro n hn
    have hnq := (mem_Icc.mp hn).2
    have hq0 : (q:ℝ) ≠ 0 := by positivity
    have heq : ((↑(q-n:ℕ) : ℝ) * (-1 / q)) = (n:ℝ)/q - ((1:ℤ):ℝ) := by
      rw [Nat.cast_sub (by omega : n ≤ q)]
      push_cast
      field_simp
      ring
    rw [heq, GRHApex.Full.linear_shift, Nat.cast_sub (by omega : n ≤ q),
      ZMod.natCast_self, zero_sub, ← mul_assoc, ← map_mul]
    simp [f]

def arg (u : ℝ) : ℂ := 2 * Real.pi * Complex.I * u

theorem arg_norm (u : ℝ) : ‖arg u‖ = 2 * Real.pi * |u| := by
  simp [arg, abs_of_pos Real.pi_pos]

theorem phase_error (u : ℝ) : ‖phase u - 1 - arg u‖ ≤ 3 * ‖arg u‖^2 := by
  by_cases h : ‖arg u‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  · refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_phase,norm_one]
    nlinarith

/-- The removable error in replacing the geometric denominator by its
linear term is bounded uniformly, including the Nyquist frequency. -/
theorem linear_error (N : ℕ) {u : ℝ} (h0 : u ≠ 0) (hu : |u| ≤ 1/2) :
    ‖GRHApex.Full.linearSum N u - (phase (((N:ℝ)+1)*u) - phase u) / arg u‖ ≤ 12 := by
  have ha : 0 < ‖arg u‖ := by rw [arg_norm]; exact mul_pos (by positivity) (abs_pos.mpr h0)
  have he : GRHApex.Full.linearSum N u * (phase u - 1) =
      phase (((N:ℝ)+1)*u) - phase u := by
    have ht : GRHApex.Full.linearSum N u =
        phase u * ∑ k ∈ range N, phase u ^ k := by
      unfold GRHApex.Full.linearSum GRHApex.Full.block
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      unfold phase
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [ht,mul_assoc,geom_sum_mul, mul_sub, mul_one]
    congr 1
    unfold phase
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hap := norm_pos_iff.mp ha
  have hp := abs_pos.mpr h0
  rw [← he, ← neg_sub, norm_neg, div_sub' hap, mul_comm (arg u),
    ← mul_sub, norm_div, norm_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul (GRHApex.Full.norm_linear h0 hu)
    (phase_error u) (norm_nonneg _) (by positivity)) ha.le).trans ?_
  rw [arg_norm]
  have hpi := Real.pi_pos
  field_simp
  linarith [Real.pi_lt_four]

def harmonicSum (χ : DirichletCharacter ℂ q) (H : ℕ) (α : ℝ) :=
  ∑ h ∈ Icc 1 H, χ h * phase (h * α) / h

theorem half_error (χ : DirichletCharacter ℂ q) (N H : ℕ) (hH : 2*H ≤ q)
    {s : ℝ} (hs : |s| = 1) :
    ‖halfSum χ N H s - ((q:ℂ) / arg s) *
      (harmonicSum χ H (((N:ℝ)+1)*(s/q)) - harmonicSum χ H (s/q))‖ ≤ 12 * H := by
  rw [halfSum,harmonicSum,harmonicSum,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 12 ?_).trans_eq
    (by simp [nsmul_eq_mul,mul_comm]))
  intro h hh
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  have hp : 0 < h := h1
  have hq0 := NeZero.pos q
  let u := h*(s/(q:ℝ))
  have hu : |u| = (h:ℝ)/q := by
    unfold u
    rw [abs_mul,abs_div,hs,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _),← mul_div_assoc,mul_one]
  have h0 := abs_pos.mp (show 0 < |u| by rw [hu]; positivity)
  have hm : |u| ≤ 1/2 := by
    rw [hu,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast (by omega : 2*h ≤ q)
  have ht := linear_error N h0 hm
  refine le_trans ?_ ((mul_le_of_le_one_left (norm_nonneg (GRHApex.Full.linearSum N u -
    (phase (((N:ℝ)+1)*u) - phase u) / arg u)) (χ.norm_le_one h)).trans ht)
  rw [← norm_mul]
  apply le_of_eq
  congr 1
  rw [show (h:ℝ)*(((N:ℝ)+1)*(s/q)) = ((N:ℝ)+1)*u by unfold u; ring]
  have hn : arg s ≠ 0 := norm_pos_iff.mp (by rw [arg_norm,hs]; positivity)
  rw [show arg u = arg s * h / q by unfold u arg; push_cast; ring]
  unfold u
  field_simp

end
end GRHCanon.MV
