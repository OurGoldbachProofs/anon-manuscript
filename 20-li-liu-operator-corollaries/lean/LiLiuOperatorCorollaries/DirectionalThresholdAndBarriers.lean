import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff

theorem directional_iff {G pp pw c S t : ℝ} (h : G = pp + pw) (h' : G = c * S - t) :
    t < c * S - pw ↔ 0 < pp := by
  constructor <;> intro <;> linarith

theorem proper_power_witness :
    152 = 81 + 71 ∧ 81 = 3 ^ 4 ∧ Nat.Prime 3 ∧ ¬ Nat.Prime 81 ∧ Nat.Prime 71 ∧
    Nat.Coprime 81 152 ∧ Nat.Coprime 71 152 ∧
    152 < 3 * 71 ∧ 3 * 81 < 2 * 152 := by decide

/-- Restrict the Euler operator to the ray (tu,tv) through a point of the line. -/
def radialEuler (f : ℝ → ℝ) (t : ℝ) := f t + t * deriv f t

theorem radialEuler_jet (r : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    radialEuler^[r] (fun t => (t - 1)^r * f t) 1 = r.factorial * f 1 := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    let g : ℝ → ℝ := fun t =>
      (t - 1) * f t + t * ((r + 1 : ℝ) * f t + (t - 1) * deriv f t)
    have hdf := (contDiff_infty_iff_deriv.mp hf)
    have hg : ContDiff ℝ ∞ g := by
      have := hdf.2
      unfold g
      fun_prop
    have step : radialEuler (fun t => (t - 1)^(r+1) * f t) =
        fun t => (t - 1)^r * g t := by
      funext t
      have hd := (((hasDerivAt_id' t).sub_const 1).pow (r+1)).mul
        (hdf.1 t).hasDerivAt
      unfold radialEuler g
      erw [hd.deriv]
      simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    rw [Function.iterate_succ_apply, step, ih g hg, Nat.factorial_succ]
    unfold g
    push_cast
    ring

theorem normal_derivative (r : ℕ) (u v : ℝ) (huv : u + v = 1)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    radialEuler^[r] (fun t => (t*u + t*v - 1)^r * f (t*u) * g (t*v) / r.factorial) 1 =
      f u * g v := by
  let h : ℝ → ℝ := fun t => f (t*u) * g (t*v) / r.factorial
  have hh : ContDiff ℝ ∞ h := by
    unfold h
    fun_prop
  have heq : (fun t => (t*u + t*v - 1)^r * f (t*u) * g (t*v) / r.factorial) =
      fun t => (t - 1)^r * h t := by
    funext t
    rw [← mul_add, huv, mul_one]
    unfold h
    ring
  rw [heq, radialEuler_jet r h hh]
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  simp only [h, one_mul]
  field_simp

theorem equal_height_vanish {r : ℕ} (hr : 0 < r) (t : ℝ) (W : ℂ) :
    (-Complex.I * ((t : ℂ) - t)) ^ r * W = 0 := by
  simp [zero_pow hr.ne']

/-- On the ray, the product of inverse powers is homogeneous of degree
    -(4+2j+2h). The adjoint is minus the radial Euler operator. -/
theorem adjoint_eigenvalue (j h : ℕ) (c : ℝ) :
    -radialEuler (fun t => c / t ^ (4 + 2*j + 2*h)) 1 =
      (3 + 2*(j : ℝ) + 2*h) * c ∧ 0 < 3 + 2*(j : ℝ) + 2*h := by
  refine ⟨?_, by positivity⟩
  have hd := (hasDerivAt_const (1 : ℝ) c).div
    ((hasDerivAt_id' (1 : ℝ)).pow (4 + 2*j + 2*h)) (by simp)
  unfold radialEuler
  erw [hd.deriv]
  simp
  ring

section Count
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eigenvalue_bound (Z : E →L[ℝ] E) {μ : ℝ} (x : E) (hx : ‖x‖ = 1)
    (he : Z x = μ • x) : μ ≤ ‖Z‖ := by
  have b := Z.le_opNorm x
  rw [he, norm_smul, hx, mul_one, mul_one, Real.norm_eq_abs] at b
  exact (le_abs_self μ).trans b

/-- The argument applies to arbitrary summands, in particular to the positive
    rank-one prime-pair operators. Any unit eigenvector above threshold suffices. -/
theorem weyl_count {K : ℕ} (A : Fin K → E →L[ℝ] E) (Z : E →L[ℝ] E)
    {ε τ M μ : ℝ} (hM : 0 < M) (ha : ∀ i, ‖A i‖ ≤ M)
    (herr : ‖Z - ∑ i, A i‖ ≤ ε) (ht : ε < τ) (hμ : τ < μ)
    (x : E) (hx : ‖x‖ = 1) (he : Z x = μ • x) :
    0 < (τ - ε) / M ∧ (τ - ε) / M ≤ K := by
  have b : ‖∑ i, A i‖ ≤ K * M :=
    (norm_sum_le _ _).trans (calc
      _ ≤ ∑ _ : Fin K, M := Finset.sum_le_sum fun i _ => ha i
      _ = _ := by simp)
  refine ⟨div_pos (sub_pos.mpr ht) hM, (div_le_iff₀ hM).mpr ?_⟩
  linarith [eigenvalue_bound Z x hx he, norm_le_norm_sub_add Z (∑ i, A i)]

theorem error_ball_exclusion (P Z : E →L[ℝ] E) {μ ε : ℝ}
    (herr : ‖Z - P‖ ≤ ε) (hμ : ε < μ) (x : E) (hx : ‖x‖ = 1)
    (he : Z x = μ • x) : P ≠ 0 := by
  intro hp
  rw [hp, sub_zero] at herr
  exact hμ.not_ge ((eigenvalue_bound Z x hx he).trans herr)
end Count

theorem psd_error_floor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Z : E →L[ℝ] E) {μ ε : ℝ} (hp : ∀ y, 0 ≤ inner ℝ (P y) y)
    (herr : ‖Z - P‖ ≤ ε) (x : E) (hx : ‖x‖ = 1) (he : Z x = μ • x) :
    -ε ≤ μ := by
  have b := (abs_real_inner_le_norm ((Z - P) x) x).trans
    (mul_le_mul_of_nonneg_right ((Z - P).le_opNorm x) (norm_nonneg _))
  rw [sub_apply, he, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hx, one_pow, mul_one, mul_one, mul_one] at b
  linarith [(abs_le.mp b).1, hp x]

/-- Correction terms after transferring the Euler operator to the inverse powers.
    The index is the pair of trivial zeros. -/
def bareDensity (r : ℕ) (f g : ℝ → ℝ) (i : ℕ × ℕ) (z : ℝ × ℝ) :=
  (z.1 + z.2 - 1)^r * f z.1 * g z.2 /
    (z.1^(2 + 2*i.1) * z.2^(2 + 2*i.2))

def bareTerm (r : ℕ) (N : ℝ) (f g : ℝ → ℝ) (i : ℕ × ℕ) :=
  (3 + 2*(i.1 : ℝ) + 2*i.2)^r / N^(2*i.1 + 2*i.2) *
    ∫ z, bareDensity r f g i z

theorem bareDensity_nonneg {r : ℕ} (hr : Even r) {f g : ℝ → ℝ}
    (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u) (i : ℕ × ℕ) :
    0 ≤ bareDensity r f g i := by
  intro z
  have h (k : ℕ) : Even (2 + 2*k) := ⟨1+k, by omega⟩
  exact div_nonneg (mul_nonneg (mul_nonneg (hr.pow_nonneg _) (hf _)) (hg _))
    (mul_nonneg ((h _).pow_nonneg _) ((h _).pow_nonneg _))

/-- Once the explicit formula supplies the convergent trivial-zero expansion,
    a single off-line point in the support forces strict separation. -/
theorem bare_zero_sum_gap {r : ℕ} (hr : Even r) {N S B₁ B₂ : ℝ}
    (hN : 0 < N) (hS : 0 < S) {f g : ℝ → ℝ}
    (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u)
    (hc : Continuous (bareDensity r f g (0, 0)))
    (hi : MeasureTheory.Integrable (bareDensity r f g (0, 0)))
    (z : ℝ × ℝ) (hz : z.1 + z.2 ≠ 1) (hu : z.1 ≠ 0) (hv : z.2 ≠ 0)
    (hfg : f z.1 * g z.2 ≠ 0)
    (hs : Summable (bareTerm r N f g))
    (hb : B₂ = (∑' i, bareTerm r N f g i) / (N^3 * r.factorial)) :
    (B₂ - B₁) / S - (-B₁ / S) = B₂ / S ∧ 0 < B₂ / S := by
  have h0 : bareDensity r f g (0, 0) z ≠ 0 := by
    unfold bareDensity
    rw [mul_assoc]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz)) hfg)
      (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))
  have hp := MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hc hi
    (bareDensity_nonneg hr hf hg _) h0
  have ht : 0 < ∑' i, bareTerm r N f g i := by
    refine hs.tsum_pos (fun i => ?_) (0, 0) ?_
    · exact mul_nonneg (by positivity)
        (MeasureTheory.integral_nonneg (bareDensity_nonneg hr hf hg i))
    · exact mul_pos (by positivity) hp
  refine ⟨by ring, ?_⟩
  rw [hb]
  positivity

theorem parity_square (E γ O : ℝ) :
    (E + γ * O)^2 - 4*E*γ*O = (E - γ * O)^2 := by ring

theorem parity_radical {E γ O D : ℝ} (hD : D = E + γ * O) (hd : 0 < D) :
    D / 2 * (1 - Real.sqrt (1 - 4*E*γ*O / D^2)) = min E (γ * O) := by
  have he : 1 - 4*E*γ*O / D^2 = (E - γ * O)^2 / D^2 := by
    rw [← parity_square, ← hD, sub_div, div_self (by positivity)]
  rw [he, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hd.le]
  rcases le_total E (γ * O) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp
    linarith
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    field_simp
    linarith

theorem sieve_ratio_bound {pp out B E O D θ γ : ℝ} (hB : B = pp - out + E + O)
    (hD : D = E + γ*O) (hd : 0 < D) (hγ : 1 < γ) (hθ : θ = 1 - 1 / γ) :
    pp = out + B - D + θ*γ*O ∧
    pp ≥ out + B - D + 1/2 * θ * D * (1 - Real.sqrt (1 - 4*E*γ*O / D^2)) := by
  have hg : 0 < γ := by linarith
  have h₁ : pp = out + B - D + θ*γ*O := by
    rw [hB, hD, hθ]
    field_simp
    ring
  have h₂ : 0 ≤ θ := by
    rw [hθ]
    exact sub_nonneg.mpr ((div_le_iff₀ hg).mpr (by linarith))
  have hm := mul_le_mul_of_nonneg_left (min_le_right E (γ * O)) h₂
  rw [← parity_radical hD hd] at hm
  exact ⟨h₁, by linarith⟩

theorem parity_positive_iff {B θ D z J : ℝ} (hθ : 0 < θ) (hd : 0 < D)
    (hz : z = (D - B) / (θ * D)) (hhi : z < 1/2) (hj : J ≤ 1) :
    0 < B - D + 1/2 * θ * D * (1 - Real.sqrt (1 - J)) ↔ J > 4*z*(1-z) := by
  have h := (eq_div_iff (mul_pos hθ hd).ne').mp hz
  have hpos : 0 < θ * D / 2 := by positivity
  have he : B - D + 1/2 * θ * D * (1 - Real.sqrt (1 - J)) =
      θ * D / 2 * (1 - 2*z - Real.sqrt (1 - J)) := by linarith
  rw [he, mul_pos_iff_of_pos_left hpos, sub_pos,
    Real.sqrt_lt (sub_nonneg.mpr hj) (by linarith)]
  constructor <;> intro <;> nlinarith

theorem even_moment_floor (q : ℝ) : 1 - q + q^2 ≥ 3 / 4 := by
  nlinarith [sq_nonneg (q - 1/2)]

/-- Seven classes; both couplings are entrywise nonnegative. The signed
    correction itself has negative entries, so no entrywise sign is imposed on it. -/
def classMass : Fin 7 → ℚ := ![2,10,5,2,0,4,1]
def classShift : Fin 7 → ℚ := ![2,0,0,0,0,-1,-1]

def coupling (s : ℚ) : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  (classMass i * classMass j - s * classShift i * classShift j) / 576

theorem coupling_marginals (s : ℚ) (i : Fin 7) :
    (∑ j, coupling s i j) = classMass i / 24 ∧
    (∑ j, coupling s j i) = classMass i / 24 := by
  have hm : ∑ j, classMass j = 24 := by norm_num [Fin.sum_univ_succ, classMass]
  have hv : ∑ j, classShift j = 0 := by norm_num [Fin.sum_univ_succ, classShift]
  have hr : (∑ j, coupling s i j) = classMass i / 24 := by
    simp only [coupling, Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hm, hv]
    ring
  refine ⟨hr, ?_⟩
  rw [← hr]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coupling, Matrix.of_apply]
  ring

theorem coupling_counterexample :
    (∀ i j, 0 ≤ coupling 0 i j ∧ 0 ≤ coupling 1 i j) ∧
    (∀ i, (∑ j, coupling 0 i j) = ∑ j, coupling 1 i j) ∧
    (∀ i, (∑ j, coupling 0 j i) = ∑ j, coupling 1 j i) ∧
    coupling 0 0 0 = 1/144 ∧ coupling 1 0 0 = 0 := by
  refine ⟨?_, fun i => (coupling_marginals 0 i).1.trans (coupling_marginals 1 i).1.symm,
    fun i => (coupling_marginals 0 i).2.trans (coupling_marginals 1 i).2.symm, ?_, ?_⟩
  · have h : ∀ i, |classShift i| ≤ classMass i := by
      intro i
      fin_cases i <;> norm_num [classShift, classMass]
    intro i j
    have h₁ := (abs_nonneg _).trans (h i)
    have h₂ := (abs_nonneg _).trans (h j)
    have h₃ := le_abs_self (classShift i * classShift j)
    rw [abs_mul] at h₃
    have h₄ := h₃.trans (mul_le_mul (h i) (h j) (abs_nonneg _) h₁)
    simp only [coupling, Matrix.of_apply, zero_mul, one_mul, sub_zero]
    exact ⟨by positivity, div_nonneg (sub_nonneg.mpr h₄) (by norm_num)⟩
  · norm_num [coupling, classMass, classShift]
  · norm_num [coupling, classMass, classShift]

theorem coupling_orthogonal (x : Fin 7 → ℚ) (hx : ∑ i, classShift i * x i = 0) :
    (coupling 0).mulVec x = (coupling 1).mulVec x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, coupling, Matrix.of_apply, zero_mul,
    sub_zero, one_mul, div_mul_eq_mul_div, sub_mul, ← Finset.sum_div,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hx, mul_zero]

/-- In a symmetric error ball about Z containing a PSD operator, zero lies
    outside the ball exactly when some Rayleigh quotient exceeds its radius. -/
theorem psd_error_ball_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Z : E →L[ℝ] E) {ε : ℝ} (hs : Z.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ (P x) x) (herr : ‖Z - P‖ ≤ ε) :
    ε < ‖Z‖ ↔ ∃ x, ε < Z.rayleighQuotient x := by
  constructor
  · intro h
    by_contra! hq
    apply h.not_ge
    rw [Z.norm_eq_iSup_rayleighQuotient hs]
    apply ciSup_le
    intro x
    have ha : 0 ≤ P.rayleighQuotient x := by
      simpa [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
        using div_nonneg (hp x) (sq_nonneg ‖x‖)
    have hb := ((Z - P).rayleighQuotient_le_norm x).trans herr
    rw [sub_eq_add_neg, ContinuousLinearMap.rayleighQuotient_add,
      ContinuousLinearMap.rayleighQuotient_neg_apply] at hb
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1], hq x⟩
  · rintro ⟨x,hx⟩
    exact hx.trans_le ((le_abs_self _).trans (Z.rayleighQuotient_le_norm x))

/-- Matrix specialization with the largest eigenvalue (the first index in
    Mathlib's antitone order), in the Euclidean operator norm. -/
theorem weyl_rank_one_matrix {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : ℕ} (v : Fin K → ι → ℝ) (Z : Matrix ι ι ℝ) (hz : Z.IsHermitian)
    {M ε τ : ℝ} (hM : 0 < M)
    (ha : ∀ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)) (Matrix.vecMulVec (v i) (v i))‖ ≤ M)
    (herr : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)) (Z - ∑ i, Matrix.vecMulVec (v i) (v i))‖ ≤ ε)
    (ht : ε < τ) (hμ : τ < hz.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    0 < (τ - ε) / M ∧ (τ - ε) / M ≤ K := by
  let s := Matrix.isSymmetric_toEuclideanLin_iff.mpr hz
  let j : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let b := s.eigenvectorBasis finrank_euclideanSpace
  rw [map_sub, map_sum] at herr
  exact weyl_count (fun i => (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)) (Matrix.vecMulVec (v i) (v i)))
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)) Z) hM ha herr ht hμ (b j) (b.norm_eq_one j)
    (by simpa only [RCLike.ofReal_real_eq_id, id_eq] using!
      s.apply_eigenvectorBasis finrank_euclideanSpace j)

end
