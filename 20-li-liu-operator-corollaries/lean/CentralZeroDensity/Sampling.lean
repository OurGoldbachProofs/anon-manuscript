module

public import Mathlib
public import CentralZeroDensity.Inputs

@[expose] public section

namespace CentralZeroDensity.Inputs
noncomputable section
open MeasureTheory ComplexConjugate

namespace LargeSieve

@[fun_prop] lemma phase_cont : Continuous phase := by unfold phase; fun_prop

lemma phase_add (u v : ℝ) : phase (u+v) = phase u * phase v := by
  simp [phase, mul_add, Complex.exp_add]

lemma phase_int (j : ℤ) : phase j = 1 := by
  simpa [phase, mul_comm] using Complex.exp_int_mul_two_pi_mul_I j

lemma phase_norm (u : ℝ) : ‖phase u‖ = 1 := by
  unfold phase
  convert Complex.norm_exp_ofReal_mul_I (2*Real.pi*u) using 3
  push_cast
  ring

lemma phase_conj (u : ℝ) : conj (phase u) = phase (-u) := by
  norm_num [phase, ← Complex.exp_conj]
  rw [map_ofNat]

def rate (u : ℝ) : ℂ := 2 * Real.pi * Complex.I * u

lemma wave_deriv (u t : ℝ) :
    HasDerivAt (fun z => phase (u*z)) (phase (u*t) * rate u) t := by
  simpa [phase, rate] using
    ((((hasDerivAt_id' t).const_mul u).ofReal_comp).const_mul
      (2 * (Real.pi : ℂ) * Complex.I)).cexp

lemma wave_zero (j : ℤ) (hj : j ≠ 0) :
    (∫ t in (0:ℝ)..2, phase (j*t)) = 0 := by
  have hn : rate j ≠ 0 := by
    unfold rate
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hj)
  apply (mul_left_inj' hn).mp
  rw [← intervalIntegral.integral_mul_const, zero_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => wave_deriv j t)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show (j:ℝ)*2 = ↑(j*2 : ℤ) by push_cast; rfl, phase_int, mul_zero]
  simp [phase]

def poly (K : Finset ℕ) (a : ℕ → ℂ) (b t : ℝ) :=
  ∑ k ∈ K, a k * phase ((k-b)*t)

@[fun_prop] lemma poly_cont (K : Finset ℕ) (a : ℕ → ℂ) (b : ℝ) :
    Continuous (poly K a b) := by unfold poly; fun_prop

lemma pair (i j : ℕ) (u v : ℂ) (b t : ℝ) :
    u * phase ((i-b)*t) * conj (v * phase ((j-b)*t)) =
    u * conj v * phase (((i:ℤ)-j : ℤ)*t) := by
  rw [map_mul, phase_conj]
  push_cast
  rw [show ((i:ℝ)-j)*t = (i-b)*t + -((j-b)*t) by ring, phase_add]
  ring

lemma energy (K : Finset ℕ) (a : ℕ → ℂ) (b : ℝ) :
    (∫ t in (0:ℝ)..2, ‖poly K a b t‖^2) = 2 * ∑ k ∈ K, ‖a k‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  have sq (z : ℂ) : (‖z‖:ℂ)^2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [sq, poly, map_sum, Finset.sum_mul, Finset.mul_sum, pair]
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _), Finset.sum_eq_single_of_mem i hi]
  · simp [phase, intervalIntegral.integral_const]
    ring
  · intro j _ hji
    rw [intervalIntegral.integral_const_mul, wave_zero _ (by omega), mul_zero]


/-- One-sided local sampling, with a free positive weight for Young's inequality. -/
lemma local_bound {P D : ℝ → ℂ} (hp : Continuous P) (hd : Continuous D)
    (diff : ∀ t, HasDerivAt P (D t) t) {L δ : ℝ} (hl : 0 < L) (hδ : 0 < δ) (x : ℝ) :
    ‖P x‖^2 ≤ ∫ t in x..x+δ, ((1/δ+L)*‖P t‖^2 + ‖D t‖^2/L) := by
  let G := fun t => L*‖P t‖^2 + ‖D t‖^2/L
  let F := fun t => 2 * inner ℝ (P t) (D t)
  have cg : Continuous G := by unfold G; fun_prop
  have cf : Continuous F := by unfold F; fun_prop
  have hg (t) : 0 ≤ G t := by unfold G; positivity
  have h : x ≤ x+δ := by linarith
  have point (y : ℝ) (hy : y ∈ Set.Icc x (x+δ)) :
      ‖P x‖^2 - (∫ t in x..x+δ, G t) ≤ ‖P y‖^2 := by
    have h1 := intervalIntegral.integral_mono_on hy.1
      (cf.neg.intervalIntegrable (μ := volume) x y) (cg.intervalIntegrable _ _) (by
        intro t _
        change -(2 * inner ℝ (P t) (D t)) ≤ L*‖P t‖^2 + ‖D t‖^2/L
        have hi := (neg_le_abs (inner ℝ (P t) (D t))).trans
          (norm_inner_le_norm (𝕜 := ℝ) (P t) (D t))
        apply le_trans (b := 2 * ‖P t‖ * ‖D t‖) (by linarith only [hi])
        field_simp
        nlinarith only [sq_nonneg (L*‖P t‖-‖D t‖)])
    simp only [Pi.neg_apply] at h1
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (diff t).norm_sq) (cf.intervalIntegrable _ _)] at h1
    have h2 := intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Filter.Eventually.of_forall hg) (cg.intervalIntegrable (μ := volume) _ _)
    linarith only [h1,h2]
  have cp : Continuous (fun t => ‖P t‖^2) := by fun_prop
  have av := intervalIntegral.integral_mono_on h (intervalIntegrable_const)
    (cp.intervalIntegrable (μ := volume) _ _) point
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at av
  simp_rw [add_mul, add_assoc, show ∀ t, L*‖P t‖^2 + ‖D t‖^2/L = G t from fun _ => rfl]
  rw [intervalIntegral.integral_add ((cp.const_mul (1/δ)).intervalIntegrable _ _)
    (cg.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  rw [← sub_le_iff_le_add, one_div, ← div_eq_inv_mul, le_div_iff₀ hδ, mul_comm]
  exact av

lemma pack {s : Finset ℝ} {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ j : ℤ, δ ≤ |x-y-j|)
    {g : ℝ → ℝ} (cg : Continuous g) (hg : ∀ t, 0 ≤ g t) :
    ∑ x ∈ s, (∫ t in Int.fract x..Int.fract x+δ, g t) ≤ ∫ t in (0:ℝ)..2, g t := by
  let A := fun x : ℝ => Set.Ioc (Int.fract x) (Int.fract x+δ)
  have dis : (s : Set ℝ).Pairwise (Function.onFun Disjoint A) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hw
    have h := sep x hx y hy hxy (⌊x⌋-⌊y⌋)
    rw [Int.cast_sub, le_abs] at h
    unfold A Int.fract at hz hw
    rcases h with h|h <;> linarith only [hz.1,hz.2,hw.1,hw.2,h]
  simp_rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hδ.le)]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
    ← integral_biUnion_finset s (s := A) (fun _ _ => measurableSet_Ioc) dis
      (fun _ _ => cg.integrableOn_Ioc)]
  apply setIntegral_mono_set cg.integrableOn_Ioc (Filter.Eventually.of_forall hg)
  apply Filter.Eventually.of_forall
  intro t ht
  obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.mp ht
  exact ⟨(Int.fract_nonneg x).trans_lt hx.1, hx.2.trans (by linarith [Int.fract_lt_one x])⟩


lemma poly_deriv (K : Finset ℕ) (a : ℕ → ℂ) (b t : ℝ) :
    HasDerivAt (poly K a b) (poly K (fun k => a k * rate (k-b)) b t) t := by
  have h := HasDerivAt.sum (u := K) (A := fun k z => a k * phase ((k-b)*z))
    (fun k _ => (wave_deriv (k-b) t).const_mul (a k))
  simp only [Finset.sum_fn] at h
  unfold poly
  simpa [poly, mul_assoc, mul_comm, mul_left_comm] using h

lemma move (K : Finset ℕ) (a : ℕ → ℂ) (b x : ℝ) :
    ‖∑ k ∈ K, a k * phase (k*x)‖ = ‖poly K a b (Int.fract x)‖ := by
  have e : (∑ k ∈ K, a k * phase (k*x)) =
      poly K a b (Int.fract x) * phase (b*Int.fract x) := by
    unfold poly
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, ← phase_add, show (k:ℝ)*x =
      ((k-b)*Int.fract x + b*Int.fract x) + ↑((k:ℤ)*⌊x⌋) by
        unfold Int.fract
        push_cast
        ring, phase_add, phase_int, mul_one]
  rw [e, norm_mul, phase_norm, mul_one]

lemma rate_bound {m n k : ℕ} (hk : k ∈ Finset.Ico m (m+n)) :
    ‖rate (k-((m:ℝ)+n/2))‖ ≤ 4*(n:ℝ) := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
  have e : |(k:ℝ)-(m+n/2)| ≤ n/2 := by
    have a : (m:ℝ) ≤ k := by exact_mod_cast h1
    have b : (k:ℝ) < m+n := by exact_mod_cast h2
    rw [abs_le]
    constructor <;> linarith
  simp only [rate, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, show ‖(2:ℂ)‖ = 2 by norm_num, abs_of_pos Real.pi_pos]
  calc
    _ ≤ 2 * 4 * ((n:ℝ)/2) := by gcongr; exact Real.pi_lt_four.le
    _ = _ := by ring

lemma primal {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (s : Finset ℝ)
    (a : ℕ → ℂ) (m n : ℕ)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ j : ℤ, δ ≤ |x-y-j|) :
    ∑ x ∈ s, ‖∑ k ∈ Finset.Ico m (m+n), a k * phase (k*x)‖^2 ≤
      16*(n+1/δ)*∑ k ∈ Finset.Ico m (m+n), ‖a k‖^2 := by
  let K := Finset.Ico m (m+n)
  let b := (m:ℝ)+n/2
  let L := 4*(n:ℝ)+1/δ
  let d := fun k : ℕ => a k * rate (k-b)
  let P := poly K a b
  let D := poly K d b
  have hl : 0 < L := by unfold L; positivity
  have cp : Continuous P := poly_cont _ _ _
  have cd : Continuous D := poly_cont _ _ _
  let g := fun t => (1/δ+L)*‖P t‖^2 + ‖D t‖^2/L
  have cg : Continuous g := by unfold g; fun_prop
  have de : ∑ k ∈ K, ‖d k‖^2 ≤ L^2 * ∑ k ∈ K, ‖a k‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    unfold d
    rw [norm_mul, mul_pow, mul_comm]
    have hr : ‖rate (k-b)‖ ≤ L :=
      (rate_bound hk).trans (le_add_of_nonneg_right (by positivity))
    gcongr
  calc
    _ ≤ ∑ x ∈ s, (∫ t in Int.fract x..Int.fract x+δ, g t) := by
      apply Finset.sum_le_sum
      intro x _
      rw [move _ _ b]
      exact local_bound cp cd (poly_deriv K a b) hl hδ _
    _ ≤ ∫ t in (0:ℝ)..2, g t := pack hδ hu sep cg (fun t => by unfold g; positivity)
    _ = (1/δ+L)*(2 * ∑ k ∈ K, ‖a k‖^2) + (2 * ∑ k ∈ K, ‖d k‖^2)/L := by
      unfold g P D
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, energy, energy]
    _ ≤ (1/δ+L)*(2 * ∑ k ∈ K, ‖a k‖^2) + (2 * (L^2 * ∑ k ∈ K, ‖a k‖^2))/L := by
      gcongr
    _ ≤ _ := by
      rw [show 2 * (L^2 * ∑ k ∈ K, ‖a k‖^2)/L = 2*L*(∑ k ∈ K, ‖a k‖^2) by
        field_simp]
      unfold L K
      nlinarith only [show 0 ≤ (1/δ)*∑ k ∈ Finset.Ico m (m+n), ‖a k‖^2 by positivity]

end LargeSieve

/-- Dual Fourier large sieve on an arbitrary translated frequency block. -/
theorem sampling_sixteen : Sampling 16 := by
  intro δ hδ hu s c m n sep
  let K := Finset.Ico m (m+n)
  let B := fun k : ℕ => ∑ x ∈ s, c x * phase (k*x)
  let a := fun k => conj (B k)
  let P := fun x : ℝ => ∑ k ∈ K, a k * phase (k*x)
  let E := ∑ k ∈ K, ‖B k‖^2
  have he : 0 ≤ E := by unfold E; positivity
  have iden : (E : ℂ) = ∑ x ∈ s, c x * P x := by
    unfold E P
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = B k * a k := by
        unfold a
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      _ = _ := by
        unfold B
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring
  have bound : E ≤ ∑ x ∈ s, ‖c x‖ * ‖P x‖ := by
    have h := norm_sum_le s (fun x => c x * P x)
    rw [← iden, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he] at h
    simpa only [norm_mul] using h
  have hp : ∑ x ∈ s, ‖P x‖^2 ≤ 16*(n+1/δ)*E := by
    simpa only [P, K, E, a, Complex.norm_conj] using
      LargeSieve.primal hδ hu s a m n sep
  change E ≤ 16*(n+1/δ)*∑ x ∈ s, ‖c x‖^2
  rcases he.eq_or_lt with h|h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  calc
    E * E ≤ (∑ x ∈ s, ‖c x‖ * ‖P x‖)^2 := by rw [← sq]; gcongr
    _ ≤ (∑ x ∈ s, ‖c x‖^2) * ∑ x ∈ s, ‖P x‖^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ (∑ x ∈ s, ‖c x‖^2) * (16*(n+1/δ)*E) := by gcongr
    _ = _ := by ring

theorem sampling_exists : ∃ C : ℝ, 0 < C ∧ Sampling C :=
  ⟨16, by norm_num, sampling_sixteen⟩

#print axioms LargeSieve.primal
#print axioms sampling_sixteen
#print axioms sampling_exists

end
end CentralZeroDensity.Inputs
