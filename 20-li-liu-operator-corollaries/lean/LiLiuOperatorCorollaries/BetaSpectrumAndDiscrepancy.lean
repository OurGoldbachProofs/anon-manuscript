import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

/-- Reflection step for the complex Mellin arguments, before duplication. -/
theorem beta_reflection_complex (r₁ r₂ w : ℂ) (h : r₁ + r₂ + w = 1) :
    Complex.sin (Real.pi * r₁) + Complex.sin (Real.pi * r₂) - Complex.sin (Real.pi * w) =
    4 * Complex.sin (Real.pi * r₁ / 2) * Complex.sin (Real.pi * r₂ / 2) *
      Complex.cos (Real.pi * w / 2) := by
  let x := Real.pi * r₁
  let y := Real.pi * r₂
  have hw : (Real.pi : ℂ) * w = Real.pi - (x + y) := by
    dsimp [x, y]
    rw [show w = 1 - (r₁ + r₂) by linear_combination h]
    ring
  change Complex.sin x + Complex.sin y - Complex.sin (Real.pi * w) =
    4 * Complex.sin (x / 2) * Complex.sin (y / 2) * Complex.cos (Real.pi * w / 2)
  have hcos := Complex.cos_sub_cos ((x - y) / 2) ((x + y) / 2)
  rw [show ((x - y) / 2 + (x + y) / 2) / 2 = x / 2 by ring,
    show ((x - y) / 2 - (x + y) / 2) / 2 = -(y / 2) by ring, Complex.sin_neg] at hcos
  have hsin := Complex.sin_two_mul ((x + y) / 2)
  rw [show 2 * ((x + y) / 2) = x + y by ring] at hsin
  rw [hw, Complex.sin_pi_sub, sub_div, Complex.cos_pi_div_two_sub, Complex.sin_add_sin, hsin]
  linear_combination 2 * Complex.sin ((x + y) / 2) * hcos

theorem beta_reflection (r₁ r₂ w : ℝ) (h : r₁ + r₂ + w = 1) :
    Real.sin (Real.pi * r₁) + Real.sin (Real.pi * r₂) - Real.sin (Real.pi * w) =
    4 * Real.sin (Real.pi * r₁ / 2) * Real.sin (Real.pi * r₂ / 2) *
      Real.cos (Real.pi * w / 2) := by
  apply Complex.ofReal_injective
  push_cast
  exact beta_reflection_complex r₁ r₂ w (by exact_mod_cast h)

/-- Left support makes the two reflected copies orthogonal. -/
theorem left_reflected_disjoint (f : ℝ → ℝ) (hf : ∀ u, 1 / 2 ≤ u → f u = 0) (u : ℝ) :
    f u * f (1 - u) = 0 := by
  rcases le_total (1/2) u with h | h
  · rw [hf u h, zero_mul]
  · rw [hf (1 - u) (by linarith), mul_zero]

/-- Reflected Beta form on real tests extended by zero. -/
def betaCentralForm (S : ℝ) (f : ℝ → ℝ) : ℝ :=
  -S * ∫ u : ℝ, f u * f (1-u)

theorem beta_left_tests (S : ℝ) (f : ℝ → ℝ) (hf : ∀ u, 1 / 2 ≤ u → f u = 0)
    (hi : MeasureTheory.Integrable fun u => f u ^ 2) :
    betaCentralForm S (fun u => f u + f (1-u)) = -2 * S * ∫ u : ℝ, f u ^ 2 ∧
    betaCentralForm S (fun u => f u - f (1-u)) = 2 * S * ∫ u : ℝ, f u ^ 2 := by
  have hr :=
    (MeasureTheory.volume.measurePreserving_sub_left (1 : ℝ)).integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hr
  have hplus (u : ℝ) : (f u + f (1-u)) * (f (1-u) + f u) = f u ^ 2 + f (1-u) ^ 2 := by
    linear_combination 2 * left_reflected_disjoint f hf u
  have hminus (u : ℝ) : (f u - f (1-u)) * (f (1-u) - f u) = -(f u ^ 2 + f (1-u) ^ 2) := by
    linear_combination 2 * left_reflected_disjoint f hf u
  have hsum := MeasureTheory.integral_add hi hr
  rw [MeasureTheory.integral_sub_left_eq_self (fun u => f u ^ 2) MeasureTheory.volume 1] at hsum
  simp only [betaCentralForm, sub_sub_cancel, hplus, hminus, MeasureTheory.integral_neg, hsum]
  constructor <;> ring

theorem reflection_parity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E →ₗᵢ[ℝ] E) (f : E) (hinv : J (J f) = f) (hleft : inner ℝ f (J f) = 0)
    (S : ℝ) :
    -S * inner ℝ (f + J f) (J (f + J f)) = -2 * S * ‖f‖ ^ 2 ∧
    -S * inner ℝ (f - J f) (J (f - J f)) = 2 * S * ‖f‖ ^ 2 := by
  have hright : inner ℝ (J f) f = 0 := (real_inner_comm _ _).trans hleft
  simp only [map_add, map_sub, hinv, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hleft, hright, real_inner_self_eq_norm_sq, J.norm_map]
  constructor <;> ring

theorem singular_interpolation {ι : Type} (s : Finset ι) (σ : ι → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, 0 ≤ σ i ∧ σ i ≤ M) :
    (∑ i ∈ s, σ i ^ 2) ≤ M * ∑ i ∈ s, σ i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

theorem singular_interpolation_tsum (σ : ℕ → ℝ) (M : ℝ) (hs : Summable σ)
    (h : ∀ i, 0 ≤ σ i ∧ σ i ≤ M) :
    (∑' i, σ i ^ 2) ≤ M * ∑' i, σ i := by
  have hsq (i : ℕ) : σ i ^ 2 ≤ M * σ i := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h i).2 (h i).1
  rw [← hs.tsum_mul_left M]
  exact Summable.tsum_le_tsum hsq
    (Summable.of_nonneg_of_le (fun i => sq_nonneg _) hsq (hs.mul_left M)) (hs.mul_left M)

/-- Squared Hilbert–Schmidt lower bound and the two upper bounds force both
remaining lower bounds. The coefficient of the cubic lower bound is c. -/
theorem beta_spectral_orders {L c C M T H : ℝ} (hL : 0 < L) (hc : 0 < c) (hC : 0 < C)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hlo : c * L ^ 3 ≤ H ^ 2)
    (hi : H ^ 2 ≤ M * T) (hm : M ≤ C * L) (ht : T ≤ C * L ^ 2) :
    c / C * L ≤ M ∧ c / C * L ^ 2 ≤ T ∧ H ^ 2 ≤ C ^ 2 * L ^ 3 ∧ 0 < H ^ 2 := by
  refine ⟨?_, ?_, ?_, lt_of_lt_of_le (by positivity) hlo⟩
  · apply le_of_mul_le_mul_right _ (show 0 < C * L ^ 2 by positivity)
    calc
      _ = c * L ^ 3 := by field_simp
      _ ≤ M * T := hlo.trans hi
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hM
  · apply le_of_mul_le_mul_left _ (show 0 < C * L by positivity)
    calc
      _ = c * L ^ 3 := by field_simp
      _ ≤ M * T := hlo.trans hi
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hT
  · exact hi.trans ((mul_le_mul hm ht hT (by positivity)).trans_eq (by ring))

/-- Strict ordering on a left-by-right square removes the triangular cutoff. -/
def discrepancyKernel (F : ℕ → ℝ) (i j : ℕ) : ℝ := if i < j then F j - F i else 0

theorem dyadic_rectangle (F : ℕ → ℝ) (a k i j : ℕ)
    (hl : a ≤ i) (hm : i < a + k) (hr : a + k ≤ j) :
    discrepancyKernel F i j = discrepancyKernel F a j + discrepancyKernel F i (a+k) -
      discrepancyKernel F a (a+k) := by
  simp only [discrepancyKernel, hm.trans_le hr, hl.trans_lt (hm.trans_le hr), hm,
    hl.trans_lt hm, ↓reduceIte]
  ring

theorem dyadic_rectangle_rank (F : ℕ → ℝ) (a k : ℕ) :
    (Matrix.of fun i j : Fin k => discrepancyKernel F (a + i.val) (a + k + j.val)).rank ≤ 2 := by
  let A : Matrix (Fin k) (Fin 2) ℝ := Matrix.of fun i => ![1, -F (a + i.val)]
  let B : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun j i => ![F (a + k + i.val), 1] j
  have fac : (Matrix.of fun i j : Fin k => discrepancyKernel F (a + i.val) (a + k + j.val)) =
      A * B := by
    ext i j
    have h : a + i.val < a + k + j.val := by omega
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, discrepancyKernel, h, sub_eq_add_neg]
  rw [fac]
  simpa using (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Quadrature form including nonuniform cell sizes. -/
theorem discrepancy_hilbert_schmidt {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (K : ι → ι → ℝ) {d : ℝ} (hd : 0 ≤ d) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hk : ∀ i ∈ s, ∀ j ∈ s, |K i j| ≤ d) :
    Real.sqrt (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j ^ 2) ≤ (∑ i ∈ s, w i) * d := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Finset.sum_nonneg hw) hd, ?_⟩
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * d ^ 2 := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hk i hi j hj).trans (le_abs_self _)))
        (mul_nonneg (hw i hi) (hw j hj))
    _ = _ := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- Stop the dyadic decomposition at the first depth with remainder at most d. -/
theorem dyadic_trace_budget {T C d V : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hV : d ≤ V)
    (h : ∀ j : ℕ, T ≤ C * (j * d + V / 2 ^ j)) :
    T ≤ C * d * (2 + Real.log (V / d) / Real.log 2) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv : 0 < V := hd.trans_le hV
  let x := Real.log (V / d) / Real.log 2
  let j := ⌈x⌉₊
  have hx : 0 ≤ x :=
    div_nonneg (Real.log_nonneg ((one_le_div hd).mpr hV)) h₂.le
  have hj : (j : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have hpow : V / d ≤ (2 : ℝ) ^ j := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (div_le_iff₀ h₂).mp (Nat.le_ceil x)
  have hr : V / 2 ^ j ≤ d := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hd).mp hpow
  refine (h j).trans ?_
  calc
    _ ≤ C * ((x + 1) * d + d) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hj hd.le) hr) hC
    _ = _ := by dsimp [x]; ring

/- Alternating atoms. All indices in the matrices and in the angle formula
start at zero. The missing right value and missing left difference vanish. -/
def atomU (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ≤ j then 1 else 0

def atomD (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i.val + 1 = j.val then 1 else 0)

theorem atomD_apply {n : ℕ} (v : ℕ → ℝ) (hv : v n = 0) (i : Fin n) :
    (atomD n).mulVec (fun j => v j.val) i = v i.val - v (i.val + 1) := by
  simp only [Matrix.mulVec, dotProduct, atomD, Matrix.of_apply, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : i.val + 1 < n
  · let b : Fin n := ⟨i.val + 1, h⟩
    have he (j : Fin n) : i.val + 1 = j.val ↔ b = j := by rw [Fin.ext_iff]
    simp [he, b]
  · simp [show i.val + 1 = n by omega, hv, Nat.ne_of_gt]

theorem atomD_transpose_apply {n : ℕ} (v : ℕ → ℝ) (hv : v 0 = 0) (i : Fin n) :
    (atomD n).transpose.mulVec (fun j => v (j.val + 1)) i = v (i.val + 1) - v i.val := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, atomD, Matrix.of_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : i.val = 0
  · simp [h, hv]
  · let b : Fin n := ⟨i.val - 1, by omega⟩
    have he (j : Fin n) : j.val + 1 = i.val ↔ j = b := by
      rw [Fin.ext_iff]
      dsimp [b]
      omega
    simp [he, b, Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

theorem alternating_atom_inverse (n : ℕ) :
    atomU n * atomD n = 1 ∧ atomD n * atomU n = 1 := by
  suffices h : atomD n * atomU n = 1 from ⟨mul_eq_one_comm.mp h, h⟩
  ext i j
  let v (a : ℕ) : ℝ := if a ≤ j.val then 1 else 0
  have hv : v n = 0 := by simp [v, not_le.mpr j.isLt]
  change (atomD n).mulVec (fun k => v k.val) i = _
  rw [atomD_apply v hv, Matrix.one_apply]
  unfold v
  split_ifs <;> norm_num <;> omega

def atomTheta {n : ℕ} (k : Fin n) : ℝ :=
  (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1)

def atomCosine (θ x : ℝ) : ℝ := Real.cos ((x + 1 / 2) * θ)

theorem atom_boundary {n : ℕ} (k : Fin n) :
    atomCosine (atomTheta k) n = 0 ∧ atomCosine (atomTheta k) (-1) = atomCosine (atomTheta k) 0 := by
  constructor
  · unfold atomCosine atomTheta
    rw [show ((n : ℝ) + 1 / 2) * ((2 * (k.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1)) =
      Real.pi / 2 + k.val * Real.pi by field_simp; ring,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  · unfold atomCosine
    rw [show (-1 + 1 / 2) * atomTheta k = -((0 + 1 / 2) * atomTheta k) by ring, Real.cos_neg]

theorem atom_second_difference (θ x : ℝ) :
    (atomCosine θ x - atomCosine θ (x + 1)) - (atomCosine θ (x - 1) - atomCosine θ x) =
    4 * Real.sin (θ / 2) ^ 2 * atomCosine θ x := by
  unfold atomCosine
  have h := Real.cos_add_cos ((x + 1 + 1 / 2) * θ) ((x - 1 + 1 / 2) * θ)
  rw [show ((x + 1 + 1 / 2) * θ + (x - 1 + 1 / 2) * θ) / 2 = (x + 1 / 2) * θ by ring,
    show ((x + 1 + 1 / 2) * θ - (x - 1 + 1 / 2) * θ) / 2 = θ by ring] at h
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hh := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hh
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hc] at h
  linear_combination -h

theorem atom_cosine_nonzero {n : ℕ} (k : Fin n) :
    (fun i : Fin n => atomCosine (atomTheta k) i.val) ≠ 0 := by
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
  have hθ : atomTheta k < Real.pi := by
    unfold atomTheta
    rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  have hp : 0 < atomTheta k := by unfold atomTheta; positivity
  have h0 : 0 < atomCosine (atomTheta k) i.val := by
    simp only [atomCosine, i, Nat.cast_zero, zero_add]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  exact fun h => h0.ne' (congrFun h i)

theorem alternating_atom_eigenvector {n : ℕ} (k : Fin n) :
    Module.End.HasEigenvector (Matrix.toLin' ((atomD n).transpose * atomD n))
      (4 * Real.sin (atomTheta k / 2) ^ 2) (fun i => atomCosine (atomTheta k) i.val) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, atom_cosine_nonzero k⟩
  let v := atomCosine (atomTheta k)
  let g (i : ℕ) := v (i - (1 : ℝ)) - v i
  have hg : g 0 = 0 := by
    simpa [g, v] using sub_eq_zero.mpr (atom_boundary k).2
  have hd : (atomD n).mulVec (fun i => atomCosine (atomTheta k) i.val) =
      fun i : Fin n => g (i.val + 1) := by
    funext i
    rw [atomD_apply (fun j => v j) (atom_boundary k).1]
    simp [g]
  rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hd]
  funext i
  rw [atomD_transpose_apply g hg, Pi.smul_apply, smul_eq_mul]
  simpa [g, v] using atom_second_difference (atomTheta k) i.val

/-- Alternating mass read between the even and odd cells. -/
theorem alternating_cells {n : ℕ} (i j : Fin n) :
    (∑ t ∈ Finset.Ico (2 * i.val + 1) (2 * j.val + 2), (-1 : ℝ) ^ t) /
      (2 * (n : ℝ) + 1) = -atomU n i j / (2 * (n : ℝ) + 1) := by
  have hp (a : ℕ) : (∑ t ∈ Finset.range (2 * a), (-1 : ℝ) ^ t) = 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, pow_succ]
      ring
  by_cases hij : i ≤ j
  · rw [Finset.sum_Ico_eq_sub _ (by omega), show 2 * j.val + 2 = 2 * (j.val + 1) by omega,
      hp, Finset.sum_range_succ, hp, pow_mul]
    simp [atomU, hij]
  · rw [Finset.Ico_eq_empty_of_le (by omega)]
    simp [atomU, hij]

/-- The harmonic loss already occurs in the reciprocal singular roots. -/
theorem alternating_log_lower (n : ℕ) :
    Real.log ((n : ℝ) + 1) / (2 * Real.pi) ≤
    ∑ k : Fin n, 1 / (2 * (2 * (n : ℝ) + 1) * Real.sin (atomTheta k / 2)) := by
  let F (a : ℕ) := Real.log ((a : ℝ) + 1)
  have ht : Real.log ((n : ℝ) + 1) = ∑ k : Fin n, (F (k.val + 1) - F k.val) := by
    rw [← Finset.sum_range (fun k => F (k+1) - F k), Finset.sum_range_sub]
    simp [F]
  rw [ht, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
  have hu : atomTheta k < Real.pi := by
    unfold atomTheta
    rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  have hp : 0 < atomTheta k / 2 := by unfold atomTheta; positivity
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have hd : F (k.val + 1) - F k.val ≤ 1 / ((k.val : ℝ) + 1) := by
    unfold F
    push_cast
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  calc
    _ ≤ 1 / ((k.val : ℝ) + 1) / (2 * Real.pi) := div_le_div_of_nonneg_right hd (by positivity)
    _ ≤ _ := by
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc
        _ ≤ 2 * (2 * (n : ℝ) + 1) * (atomTheta k / 2) :=
          mul_le_mul_of_nonneg_left (Real.sin_le hp.le) (by positivity)
        _ = (2 * (k.val : ℝ) + 1) * Real.pi := by unfold atomTheta; field_simp
        _ ≤ _ := by nlinarith [Real.pi_pos]

end
