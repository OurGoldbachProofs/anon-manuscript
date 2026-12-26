module

/- Adapted from GRHApplications.FareyLinear, Farey, Comparison
   and GRHDeep.BinaryArc (Apache-2.0)
   for all positive summands up to N. -/
public import GRHApex.PrefixCircle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Full
noncomputable section
open GRHPillars Finset
open scoped Classical
open GRHApplications (residues centre_bound log_scale comparison_inequality)
open GRHApplications.Farey (phase_shift chord displacement separated unique_near approximate)

theorem linear_shift (N : ℕ) (β : ℝ) (k : ℤ) : linearSum N (β - k) = linearSum N β := by
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, phase_shift]

/-- Geometric sum evaluated off the integers within half a period of zero. -/
theorem norm_linear {N : ℕ} {η : ℝ} (h0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖linearSum N η‖ ≤ 1 / (2 * |η|) := by
  have hpos : 0 < |η| := abs_pos.mpr h0
  have hge := chord hη
  have hne : phase η ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hge
    linarith
  have hT : linearSum N η =
      phase ((1:ℕ) * η) * ∑ k ∈ range (N + 1 - 1), phase η ^ k := by
    unfold linearSum block
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold phase
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn (x : ℝ) : ‖phase x‖ = 1 := by
    rw [phase, Complex.norm_exp]
    simp
  rw [hT, geom_sum_eq hne, norm_mul, hn, one_mul, norm_div]
  have hnum : ‖phase η ^ (N + 1 - 1) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖phase η ^ (N + 1 - 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hn, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith only [hge, mul_le_mul_of_nonneg_right hnum hpos.le]

theorem norm_linear_bound (N q a : ℕ) (α : ℝ) {D : ℝ} (hD : 0 < D)
    (h : 1 / (2 * D) ≤ |displacement α q a|) : ‖linearSum N (α - (a:ℝ)/q)‖ ≤ D := by
  have hp : 0 < |displacement α q a| := lt_of_lt_of_le (by positivity) h
  rw [← linear_shift N _ (round (α - (a:ℝ)/q))]
  apply (norm_linear (abs_pos.mp hp) (abs_sub_round _)).trans
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

def remainder (N r b : ℕ) (α : ℝ) (q a : ℕ) : ℂ :=
  model N q a α ^ 2 - if q = r then (if a = b then model N q a α ^ 2 else 0) else 0

theorem sum_remainder {N r b : ℕ} (α : ℝ) (hr : 1 ≤ r) (hb : b ∈ residues r) :
    (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ residues q, remainder N r b α q a) =
      modelSquare N α - (if r ≤ Nat.sqrt N then model N r b α ^ 2 else 0) := by
  simp only [remainder, sum_sub_distrib, sum_ite_irrel, sum_ite_eq', sum_const_zero,
    mem_Icc, hr, true_and, hb, ↓reduceIte, modelSquare]

theorem norm_remainder {N r b q a : ℕ} {α D : ℝ} (hq : 1 ≤ q) (hu : q ≤ N)
    (ha : a ∈ residues q) (hD : 0 < D)
    (hf : ¬ (q = r ∧ a = b) → 1 / (2 * ((q:ℝ) * D)) ≤ |displacement α q a|) :
    ‖remainder N r b α q a‖ ≤ (8 * D * Real.log (3 * (N:ℝ))) ^ 2 := by
  by_cases he : q = r ∧ a = b
  · simp [remainder, he.1, he.2, sq_nonneg]
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have hlin := norm_linear_bound N q a α (by positivity) (hf he)
  have hr : remainder N r b α q a = model N q a α ^ 2 := by
    unfold remainder
    split_ifs <;> simp_all only [sub_zero, not_true_eq_false, and_self]
  rw [hr, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [model, norm_mul]
  calc
    _ ≤ 8 * Real.log (3 * (N:ℝ)) / q * (q * D) :=
      mul_le_mul (centre_bound hq hu (mem_filter.mp ha).2) hlin (norm_nonneg _)
        ((norm_nonneg _).trans (centre_bound hq hu (mem_filter.mp ha).2))
    _ = _ := by field_simp

/-- At a fixed denominator all but at most one numerator enjoy the stronger
spacing bound. Each ordinary term costs only a logarithmic factor. -/
theorem row_bound {N Q r b q : ℕ} {α : ℝ} {v : ℤ} (hu : Q ≤ N) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hr : r ≤ 2 * Q) (hb : b ∈ residues r)
    (hc : |α - (b:ℝ)/r - v| ≤ 1 / (2 * (Q:ℝ) * r)) :
    ‖∑ a ∈ residues q, remainder N r b α q a‖ ≤
      320 * (Q:ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq.trans hqQ
  have hQ0 : (0:ℝ) < Q := zero_lt_one.trans_le hQ
  let close := fun a => |displacement α q a| < 1 / (2 * (q:ℝ))
  let f := fun a => ‖remainder N r b α q a‖
  have h₁ : (∑ a ∈ residues q with close a, f a) ≤
      (8 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((8 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
    · intro a ha
      have ha' := (mem_filter.mp ha).1
      apply norm_remainder hq (hqQ.trans hu) ha' (by positivity)
      intro he
      rw [show 2 * ((q:ℝ) * (2 * Q)) = 4 * q * Q by ring]
      exact separated hqQ hr ha' hb he _ hc
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (by rw [Nat.cast_le_one]; exact unique_near α q)
  have h₂ : (∑ a ∈ residues q with ¬close a, f a) ≤
      (Q:ℝ)^2 * (8 * 1 * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((8 * 1 * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
    · intro a ha
      obtain ⟨ha, hn⟩ := mem_filter.mp ha
      apply norm_remainder hq (hqQ.trans hu) ha zero_lt_one
      intro _
      rw [mul_one]
      exact le_of_not_gt hn
    · have hl : (residues q).card ≤ q := (card_filter_le _ _).trans_eq (card_range q)
      have hm : ((residues q).filter fun a => ¬close a).card ≤ Q :=
        (card_filter_le _ _).trans (hl.trans hqQ)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hm).trans (le_self_pow₀ hQ (by decide)))
        (sq_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  change (∑ a ∈ residues q, f a) ≤ _
  rw [← sum_filter_add_sum_filter_not _ close f]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- A single reduced Dirichlet approximant captures the large model term.
All other models together cost at most a constant times Q³ log²(3N), with
Q the integer square root of N. -/
theorem farey_model (N : ℕ) (hN : 16 ≤ N) (α : ℝ) :
    ∃ (r b : ℕ) (k : ℤ), 1 ≤ r ∧ r ≤ 2 * Nat.sqrt N ∧ b ∈ residues r ∧
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) ∧
      ‖modelSquare N α - (if r ≤ Nat.sqrt N then model N r b α ^ 2 else 0)‖ ≤
        100000 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hQ := Nat.sqrt_pos.mpr (show 0 < N by omega)
  obtain ⟨r, b, k, hr, hu, hb, hc⟩ := approximate α hQ
  refine ⟨r, b, k, hr, hu, hb, hc, ?_⟩
  rw [← sum_remainder α hr hb]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun q hq => row_bound (Nat.sqrt_le_self N)
      (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hu hb hc)).trans ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ = 320 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem model_mass_nonneg (N : ℕ) (x : ℝ) : 0 ≤ modelMass N x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem model_square_norm (N : ℕ) (x : ℝ) :
    ‖modelSquare N x‖ ≤ modelMass N x := by
  unfold modelSquare modelMass
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_pow _ _).le)

theorem model_le_mass {N r b : ℕ} (x : ℝ) (hr : 1 ≤ r) (hu : r ≤ Nat.sqrt N)
    (hb : b ∈ residues r) : ‖model N r b x‖^2 ≤ modelMass N x := by
  refine le_trans (single_le_sum (f := fun a => ‖model N r a x‖^2)
    (fun _ _ => sq_nonneg _) hb) ?_
  exact single_le_sum (f := fun q => ∑ a ∈ residues q, ‖model N q a x‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨hr,hu⟩)

theorem model_large_denominator {N r b : ℕ} (x : ℝ) (hn : 16 ≤ N)
    (hr : Nat.sqrt N < r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b ∈ residues r) :
    ‖model N r b x‖^2 ≤ 40000 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
  have hq : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr hn
  have hq' : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast (show 1 ≤ Nat.sqrt N by omega)
  have hq0 : (0:ℝ) < Nat.sqrt N := by linarith
  have hqn : r ≤ N := by
    exact hu.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ Nat.sqrt N)).trans (Nat.sqrt_le N))
  have h1 : 1 ≤ N := by omega
  have hL := log_scale h1
  have hbnd : ‖linearSum N (x - b/r)‖ ≤ 6 * (N:ℝ) := by
    unfold linearSum
    refine (norm_sum_le _ _).trans ?_
    simp only [Ar.norm_phase, sum_const, nsmul_eq_mul, mul_one]
    exact block_card h1
  have hcen := centre_bound (by omega : 1 ≤ r) hqn (mem_filter.mp hb).2
  calc
    _ ≤ (8 * Real.log (3 * (N:ℝ)) / Nat.sqrt N * (6 * (4 * (Nat.sqrt N : ℝ)^2)))^2 := by
      rw [model, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul (hcen.trans (div_le_div_of_nonneg_left (by positivity)
        hq0 (Nat.cast_le.mpr hr.le))) (hbnd.trans
          (mul_le_mul_of_nonneg_left (GRHApplications.Arc.scale h1) (by norm_num))) (norm_nonneg _) (by positivity)
    _ = 36864 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num

/-- The error on a single Dirichlet arc, including the omitted prime powers. -/
theorem arc_explicit (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → ∀ (α : ℝ) (r b : ℕ) (k : ℤ),
      1 ≤ r → r ≤ 2 * Nat.sqrt N → b ∈ residues r →
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) →
      ‖primeSum N α - model N r b α‖^2 ≤
        2 * 10^40 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
  intro N hN α r b k hr hu hb hβ
  have hg' := prefix_grid hg hN hr hu hb hβ N le_rfl
  have hL := log_scale (show 1 ≤ N by omega)
  have hG := hg'.trans (mul_le_mul_of_nonneg_left (GRHApplications.Arc.scale
    (show 1 ≤ N by omega)) (by positivity))
  rw [← grid_identity] at hG
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (mangoldt N α) _) 2).trans ?_
  have h0 : 0 ≤ (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by positivity
  nlinarith only [h0, hG, power_error hN α, sq_nonneg
    (‖primeSum N α - mangoldt N α‖ - ‖mangoldt N α - model N r b α‖)]

theorem pointwise (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → ∀ x : ℝ, ‖discrepancy N x‖^2 ≤
      2 * 10^41 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 * totalMass N x := by
  let D : ℝ := 2 * 10^40
  have hD : 0 < D := by unfold D; positivity
  intro N hn x
  let U := (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨r,b,k,hr,hu,hb,hx,ht⟩ := farey_model N hn x
  have he : ‖primeSum N x - model N r b x‖^2 ≤ D * U := by
    simpa only [U, D, mul_assoc] using arc_explicit hg N hn x r b k hr hu hb hx
  let M := if r ≤ Nat.sqrt N then model N r b x else 0
  have hm : ‖M‖^2 ≤ modelMass N x := by
    unfold M
    split
    · next h => exact model_le_mass x hr h hb
    · simpa using model_mass_nonneg N x
  have hR : ‖modelSquare N x - M^2‖ ≤ 100000 * U := by
    have hid : M^2 = if r ≤ Nat.sqrt N then model N r b x ^ 2 else 0 := by
      unfold M
      split <;> simp
    rw [hid]
    refine ht.trans ?_
    unfold U
    rw [← mul_assoc]
    have h1 := log_scale (show 1 ≤ N by omega)
    gcongr
    norm_num
  have hE : ‖primeSum N x - M‖^2 ≤ 2 * (D + 40000) * U := by
    unfold M
    split
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hU)
    · next h =>
      have hx' : ‖model N r b x‖^2 ≤ 40000 * U := by
        simpa only [U, mul_assoc] using model_large_denominator x hn (lt_of_not_ge h) hu hb
      rw [sub_zero]
      have hsum := norm_add_sq (primeSum N x - model N r b x) (model N r b x)
      rw [sub_add_cancel] at hsum
      linarith only [he, hx', hsum]
  refine (comparison_inequality hm (model_square_norm N x) hE hR).trans ?_
  rw [← add_mul, ← mul_assoc 4, mul_assoc (2 * 10^41)]
  have hn0 := model_mass_nonneg N x
  unfold totalMass
  gcongr ?_ * _ * _
  unfold D
  norm_num

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      10^44 * Real.sqrt N * Real.log (3 * (N:ℝ))^5 * ((N:ℝ) / 2)^2 := by
  let D : ℝ := 2 * 10^41
  have hD : 0 < D := by unfold D; positivity
  intro N hN
  let L := Real.log (3 * (N:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have hs : (Nat.sqrt N : ℝ)^3 ≤ Real.sqrt N * N := by
    have ht : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
    rw [show (Nat.sqrt N : ℝ)^3 = Nat.sqrt N * (Nat.sqrt N : ℝ)^2 by ring]
    exact mul_le_mul ((Real.le_sqrt (by positivity) (by positivity)).mpr ht) ht
      (sq_nonneg _) (Real.sqrt_nonneg _)
  let A := D * (Nat.sqrt N : ℝ)^3 * L^4
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∫ x in (0:ℝ)..1, A * totalMass N x := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (((discrepancy_cont N).norm.pow 2).intervalIntegrable _ _)
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => pointwise hg N hN x)
    _ ≤ A * (96 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hN) hA
    _ ≤ D * (Real.sqrt N * N) * L^4 * (96 * N * L) := by
      unfold A
      gcongr
    _ = 384 * D * Real.sqrt N * L^5 * ((N:ℝ)/2)^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

end
end GRHApex.Full
