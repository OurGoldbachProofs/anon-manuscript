module

/- Adapted from GRHDeep.BinaryFarey and BinaryThree (Apache-2.0).
   The left endpoint now contributes a single term of norm one. -/
public import GRHApex.FlatCircle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Flat
noncomputable section
open GRHPillars Finset
open GRHApplications (phase_plus residues centre_bound log_scale comparison_inequality)
open scoped Classical

theorem linear_shift (N : ℕ) (β : ℝ) (k : ℤ) : linearSum N (β - k) = linearSum N β := by
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, GRHApplications.Farey.phase_shift]

theorem linear_variation {N : ℕ} (hN : 1 ≤ N) (η : ℝ) :
    ‖linearSum N η * (phase η - 1)‖ ≤ 2 := by
  let T (n : ℕ) := (weight N n : ℂ) * phase (n * η)
  let w (n : ℕ) := weight N n
  have hle : 1 ≤ 2*N := by omega
  have hl : w 1 = 1 := weight_one hN (by exact_mod_cast hN)
  have hu : w (2*N) = 0 := weight_zero hN (by push_cast; exact le_rfl)
  have hT : T 1 = phase η := by
    change (w 1 : ℂ) * _ = _
    rw [hl,Complex.ofReal_one,one_mul,Nat.cast_one,one_mul]
  have hU : T (2*N) = 0 := by
    change (w (2*N) : ℂ) * _ = _
    rw [hu,Complex.ofReal_zero,zero_mul]
  have hs : linearSum N η = ∑ n ∈ Ico 1 (2*N), T n := by
    change (∑ n ∈ Icc 1 (2*N), T n) = _
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hle, hU, add_zero]
  have ht := sum_Ico_sub T hle
  rw [hU, hT, zero_sub] at ht
  have he : linearSum N η * (phase η - 1) + phase η =
      ∑ n ∈ Ico 1 (2*N), ((w n - w (n+1):ℝ):ℂ) * phase (↑(n+1 : ℕ)*η) := by
    rw [hs, sum_mul, ← sub_neg_eq_add, ← ht, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold T w
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,phase_plus,Complex.ofReal_sub]
    ring
  have hb : ‖linearSum N η * (phase η - 1) + phase η‖ ≤ 1 := by
    rw [he]
    refine (norm_sum_le _ _).trans_eq ?_
    have hv := sum_Ico_sub w hle
    rw [hu,hl,zero_sub] at hv
    rw [← neg_inj, ← hv, ← sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    have h : w (n+1) ≤ w n := weight_anti hN (by exact_mod_cast Nat.le_succ n)
    rw [norm_mul,Ar.norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h), neg_sub]
  have hn := norm_sub_le (linearSum N η * (phase η - 1) + phase η) (phase η)
  rw [add_sub_cancel_right,Ar.norm_phase] at hn
  linarith only [hb,hn]

theorem norm_linear_bound {N : ℕ} (hN : 1 ≤ N) (q a : ℕ) (α : ℝ) {D : ℝ} (hD : 0 < D)
    (h : 1 / (2 * D) ≤ |GRHApplications.Farey.displacement α q a|) :
    ‖linearSum N (α - (a:ℝ)/q)‖ ≤ 3 * D := by
  let η := GRHApplications.Farey.displacement α q a
  have hc : 2 / D ≤ ‖phase η - 1‖ := by
    refine le_trans (b := 4 * |η|) ?_ (GRHApplications.Farey.chord (abs_sub_round _))
    exact (show 2 / D = 4 * (1 / (2 * D)) by ring).trans_le
      (mul_le_mul_of_nonneg_left h (by norm_num))
  have hv := linear_variation hN η
  rw [norm_mul] at hv
  rw [← linear_shift N _ (round (α - (a:ℝ)/q))]
  change ‖linearSum N η‖ ≤ _
  have hh := (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans hv
  rw [← mul_div_assoc, div_le_iff₀ hD] at hh
  linarith

open GRHApplications.Farey (displacement separated unique_near)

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
    ‖remainder N r b α q a‖ ≤ (24 * D * Real.log (3 * (N:ℝ))) ^ 2 := by
  by_cases he : q = r ∧ a = b
  · simp [remainder, he.1, he.2, sq_nonneg]
  have hn : 0 < (q:ℝ) := by exact_mod_cast hq
  have hlin := norm_linear_bound (hq.trans hu) q a α (by positivity) (hf he)
  have hr : remainder N r b α q a = model N q a α ^ 2 := by
    unfold remainder
    split_ifs <;> simp_all only [sub_zero, not_true_eq_false, and_self]
  rw [hr, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [model, norm_mul]
  calc
    _ ≤ 8 * Real.log (3 * (N:ℝ)) / q * (3 * (q * D)) :=
      mul_le_mul (centre_bound hq hu (mem_filter.mp ha).2) hlin (norm_nonneg _)
        ((norm_nonneg _).trans (centre_bound hq hu (mem_filter.mp ha).2))
    _ = _ := by field_simp; ring

/-- At a fixed denominator all but at most one numerator enjoy the stronger
spacing bound. Each ordinary term costs only a logarithmic factor. -/
theorem row_bound {N Q r b q : ℕ} {α : ℝ} {v : ℤ} (hu : Q ≤ N) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hr : r ≤ 2 * Q) (hb : b ∈ residues r)
    (hc : |α - (b:ℝ)/r - v| ≤ 1 / (2 * (Q:ℝ) * r)) :
    ‖∑ a ∈ residues q, remainder N r b α q a‖ ≤
      2880 * (Q:ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq.trans hqQ
  have hQ0 : (0:ℝ) < Q := zero_lt_one.trans_le hQ
  let close := fun a => |displacement α q a| < 1 / (2 * (q:ℝ))
  let f := fun a => ‖remainder N r b α q a‖
  have h₁ : (∑ a ∈ residues q with close a, f a) ≤
      (24 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((24 * (2 * (Q:ℝ)) * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
    · intro a ha
      have ha' := (mem_filter.mp ha).1
      apply norm_remainder hq (hqQ.trans hu) ha' (by positivity)
      intro he
      rw [show 2 * ((q:ℝ) * (2 * Q)) = 4 * q * Q by ring]
      exact separated hqQ hr ha' hb he _ hc
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (by rw [Nat.cast_le_one]; exact unique_near α q)
  have h₂ : (∑ a ∈ residues q with ¬close a, f a) ≤
      (Q:ℝ)^2 * (24 * 1 * Real.log (3 * (N:ℝ))) ^ 2 := by
    refine (sum_le_card_nsmul _ f ((24 * 1 * Real.log (3 * (N:ℝ))) ^ 2) ?_).trans ?_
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
        10^8 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hQ := Nat.sqrt_pos.mpr (show 0 < N by omega)
  obtain ⟨r, b, k, hr, hu, hb, hc⟩ := GRHApplications.Farey.approximate α hQ
  refine ⟨r, b, k, hr, hu, hb, hc, ?_⟩
  rw [← sum_remainder α hr hb]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
    (fun q hq => row_bound (Nat.sqrt_le_self N)
      (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hu hb hc)).trans ?_)
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ = 2880 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by ring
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
    ‖model N r b x‖^2 ≤ 40000 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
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
    refine le_trans (b := ∑ _n ∈ support N, (1:ℝ)) ?_ ?_
    · refine sum_le_sum fun n _ => ?_
      rw [norm_mul, Ar.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weight_mem h1 n).1]
      exact (weight_mem h1 n).2
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact support_card N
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

private theorem norm_sq_add (z w : ℂ) : ‖z+w‖^2 ≤ 2 * (‖z‖^2 + ‖w‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - ‖w‖)]

theorem pointwise (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → ∀ x : ℝ, ‖discrepancy N x‖^2 ≤
      10^56 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 * totalMass N x := by
  let D : ℝ := 10^55
  have hD : 0 < D := by unfold D; positivity
  intro N hn x
  let U := (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2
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
  have hR : ‖modelSquare N x - M^2‖ ≤ 10^8 * U := by
    have hid : M^2 = if r ≤ Nat.sqrt N then model N r b x ^ 2 else 0 := by
      unfold M
      split <;> simp
    rw [hid]
    refine ht.trans ?_
    unfold U
    rw [← mul_assoc]
  have hE : ‖primeSum N x - M‖^2 ≤ 2 * (D + 40000) * U := by
    unfold M
    split
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hU)
    · next h =>
      have hx' : ‖model N r b x‖^2 ≤ 40000 * U := by
        simpa only [U, mul_assoc] using model_large_denominator x hn (lt_of_not_ge h) hu hb
      rw [sub_zero]
      have hsum := norm_sq_add (primeSum N x - model N r b x) (model N r b x)
      rw [sub_add_cancel] at hsum
      linarith only [he, hx', hsum]
  refine (comparison_inequality hm (model_square_norm N x) hE hR).trans ?_
  rw [← add_mul, ← mul_assoc 4, mul_assoc (10^56)]
  have hn0 := model_mass_nonneg N x
  unfold totalMass
  gcongr ?_ * _ * _
  unfold D
  norm_num

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      10^59 * Real.sqrt N * Real.log (3 * (N:ℝ))^3 * ((N:ℝ) / 2)^2 := by
  let D : ℝ := 10^56
  have hD : 0 < D := by unfold D; positivity
  intro N hN
  let L := Real.log (3 * (N:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have hs : (Nat.sqrt N : ℝ)^3 ≤ Real.sqrt N * N := by
    have ht : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
    rw [show (Nat.sqrt N : ℝ)^3 = Nat.sqrt N * (Nat.sqrt N : ℝ)^2 by ring]
    exact mul_le_mul ((Real.le_sqrt (by positivity) (by positivity)).mpr ht) ht
      (sq_nonneg _) (Real.sqrt_nonneg _)
  let A := D * (Nat.sqrt N : ℝ)^3 * L^2
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∫ x in (0:ℝ)..1, A * totalMass N x := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (((discrepancy_cont N).norm.pow 2).intervalIntegrable _ _)
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => pointwise hg N hN x)
    _ ≤ A * (240 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hN) hA
    _ ≤ D * (Real.sqrt N * N) * L^2 * (240 * N * L) := by
      unfold A
      gcongr
    _ = 960 * D * Real.sqrt N * L^3 * ((N:ℝ)/2)^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

end
end GRHApex.Flat
