module

/- Weighted grid projection and Sobolev restriction, using the orthogonality
   and non-unit estimates of GRHPillars.ArGrid (Apache-2.0). -/
public import GRHApex.FlatWeight
public import GRHDeep.BinaryGrid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Flat
noncomputable section
open GRHPillars GRHPillars.Ar GRHApplications MeasureTheory Finset

open GRHDeep.Weighted (grid grid_value addWeight weightedPoly weighted_cont)
variable {N j t r b q : ℕ} {β Δ : ℝ}

theorem grid_differentiable (N j q a : ℕ) : ContDiff ℝ 1 (grid N q a (bump N j)) := by
  unfold grid weightedPoly phase
  have hc : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  simp only [Complex.ofReal_mul]
  fun_prop

theorem grid_deriv (N j q a : ℕ) (β : ℝ) :
    deriv (grid N q a (bump N j)) β / ((4*(N:ℝ):ℝ):ℂ) = 10 * grid N q a (tangent N j) β := by
  unfold grid weightedPoly
  simp_rw [← mul_assoc]
  rw [deriv_poly, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [tangent, dWeight, GRHDeep.Weighted.scale]
  push_cast
  ring

theorem grid_energy (hg : PrimitiveGRH) (hN : 16 ≤ N) (hl : N ≤ j) (hj : j ≤ 3*N) [NeZero q] (hq : (q:ℝ) ≤ 4*N)
    (hΔ : 1/(4*(N:ℝ)) ≤ Δ) (hu : Δ ≤ 1/2) :
    (∑ a ∈ range q, ∫ β in -Δ..Δ, energy (4*N) (grid N q a (bump N j)) β) ≤
      3 * 10^50 * Real.log (3*(N:ℝ))^2 * q * (4*N) * Δ := by
  obtain ⟨_,p⟩ := base_taper hN hl hj
  obtain ⟨_,p'⟩ := derivative_taper hN hl hj
  have h₀ := grid_value hg hN p hq hΔ hu
  have h₁ := grid_value hg hN p' hq hΔ hu
  have h (a : ℕ) : (∫ β in -Δ..Δ, energy (4*N) (grid N q a (bump N j)) β) =
      (∫ β in -Δ..Δ, ‖grid N q a (bump N j) β‖^2) +
      ‖(10:ℂ)‖^2 * (∫ β in -Δ..Δ, ‖grid N q a (tangent N j) β‖^2) := by
    simp only [energy, grid_deriv,norm_mul,mul_pow]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_add (((weighted_cont _ _ _).norm.pow 2).intervalIntegrable _ _)
      ((((weighted_cont _ _ _).norm.pow 2).const_mul _).intervalIntegrable _ _)
  simp_rw [h, sum_add_distrib, ← mul_sum]
  norm_num only [Complex.norm_ofNat]
  have hd := (show 0 ≤ 1/(4*(N:ℝ)) by positivity).trans hΔ
  linarith only [h₀,h₁,show 0 ≤ Real.log (3*(N:ℝ))^2 * q * (4*N) * Δ by positivity]

theorem single_arc (hg : PrimitiveGRH) (hN : 16 ≤ N) (hl : N ≤ j) (hj : j ≤ 3*N) [NeZero q] (hq : (q:ℝ) ≤ 4*N)
    {a : ℕ} (ha : a < q) {β : ℝ} (hβ : |β| + 1/(4*(N:ℝ)) ≤ Δ) (hu : Δ ≤ 1/2) :
    ‖grid N q a (bump N j) β‖^2 ≤
      2 * (3*10^50 * Real.log (3*(N:ℝ))^2 * q * (4*N) * Δ) * (4*N) := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hδ : 1/(4*(N:ℝ)) ≤ Δ := by linarith only [hβ, abs_nonneg β]
  have hδ0 : 0 ≤ Δ := le_trans (by positivity) hδ
  refine Arc.energy_translate (grid_differentiable N j q a) (by positivity) hβ ?_
  refine le_trans ?_ (grid_energy hg hN hl hj hq hδ hu)
  exact single_le_sum (f := fun b => ∫ t in -Δ..Δ, energy (4*N) (grid N q b (bump N j)) t)
    (fun _ _ => intervalIntegral.integral_nonneg (neg_le_self hδ0)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_range.mpr ha)

/-- Keep the exterior denominator and Farey width at every smaller scale. -/
theorem piece_bound (hg : PrimitiveGRH) (hN : 16 ≤ N)
    (ht : 16 ≤ t) (hj : t ≤ j) (hu : j ≤ 3*t) (hjN : j ≤ N)
    (hr : 1 ≤ r) (hrQ : r ≤ 2 * N.sqrt) (hrt : r ≤ 4*t) (hb : b < r)
    (hβ : |β| ≤ 1 / (2 * (N.sqrt:ℝ) * r)) :
    ‖grid t r b (bump t j) β‖^2 ≤
      10^53 * Real.log (3 * (N:ℝ))^2 * N.sqrt * t := by
  have hQ : (4:ℝ) ≤ N.sqrt := by exact_mod_cast (Nat.le_sqrt.mpr hN : 4 ≤ N.sqrt)
  have hq0 : (0:ℝ) < N.sqrt := by linarith
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have ht' : (16:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hδ : 1 / (2 * (N.sqrt:ℝ) * r) + 1 / (4*(t:ℝ)) ≤ 1/2 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
      (show 8 ≤ 2 * (N.sqrt:ℝ) * r by nlinarith only [hQ,hr1])
    linarith only [hh,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
      (show 8 ≤ 4*(t:ℝ) by linarith)]
  let : NeZero r := ⟨by omega⟩
  refine (single_arc hg ht hj hu (by exact_mod_cast hrt) hb (add_le_add_left hβ _) hδ).trans ?_
  have htQ : (t:ℝ) ≤ 4 * (N.sqrt:ℝ)^2 :=
    (Nat.cast_le.mpr (hj.trans hjN)).trans (Arc.scale (by omega))
  have hscale : 2*(t:ℝ) / N.sqrt + r ≤ 10 * N.sqrt := by
    have : 2*(t:ℝ) / N.sqrt ≤ 8 * N.sqrt := by
      rw [div_le_iff₀ hq0]
      linarith only [htQ]
    linarith only [this,show (r:ℝ) ≤ 2 * N.sqrt by exact_mod_cast hrQ]
  have hlog : 0 ≤ Real.log (3 * (t:ℝ)) := Real.log_nonneg (by linarith)
  have htN := hj.trans hjN
  calc
    _ = 24 * 10^50 * Real.log (3 * (t:ℝ))^2 * (2*t / (N.sqrt:ℝ) + r) * t := by
      field_simp
      ring
    _ ≤ 24 * 10^50 * Real.log (3 * (N:ℝ))^2 * (10 * N.sqrt) * t := by gcongr
    _ = 240 * 10^50 * Real.log (3 * (N:ℝ))^2 * N.sqrt * t := by ring
    _ ≤ _ := by gcongr; norm_num

def support (j : ℕ) := Icc 1 (2*j)

def prefixSum (j r b : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ support j, addWeight r b n * ((weight j n:ℂ) * phase (n*β))

theorem prefix_diff (ht : 16 ≤ t) (hj : t ≤ j) (hu : j ≤ 3*t) (r b : ℕ) (β : ℝ) :
    prefixSum j r b β - prefixSum t r b β = grid t r b (bump t j) β := by
  have hsum (i : ℕ) (hi : t ≤ i) (hi' : i ≤ 3*t) :
      prefixSum i r b β = ∑ n ∈ Icc 1 (6*t),
        addWeight r b n * ((weight i n:ℂ) * phase (n*β)) := by
    refine sum_subset (Icc_subset_Icc le_rfl (by omega : 2*i ≤ 6*t)) ?_
    intro n hn h
    simp only [support,mem_Icc] at hn h
    rw [weight_zero (by omega : 1 ≤ i) (by exact_mod_cast (show 2*i ≤ n by omega))]
    simp
  rw [hsum _ hj hu, hsum t le_rfl (by omega), ← sum_sub_distrib]
  symm
  unfold grid weightedPoly block
  refine Eq.trans ?_ (sum_subset (s₁ := Icc t (6*t)) (s₂ := Icc 1 (6*t))
    (Icc_subset_Icc (by omega) le_rfl) ?_)
  · refine sum_congr rfl fun n _ => ?_
    rw [bump, Complex.ofReal_sub]
    ring
  intro n hn h
  simp only [mem_Icc] at hn h
  rw [weight_one (by omega : 1 ≤ j) (by exact_mod_cast (show n ≤ j by omega)),
    weight_one (by omega : 1 ≤ t) (by exact_mod_cast (show n ≤ t by omega)), sub_self]

open ArithmeticFunction

theorem small_prefix (hj1 : 1 ≤ j) (hN : 16 ≤ N) (hr : 1 ≤ r)
    (hb : b ∈ residues r) (β : ℝ) (hj : j ≤ N) (hu : j ≤ 8*N.sqrt) :
    ‖prefixSum j r b β‖^2 ≤ 10^54 * Real.log (3 * (N:ℝ))^2 * N.sqrt * j := by
  have hL := log_scale (show 1 ≤ N by omega)
  have hc := (centre_totient hr (mem_filter.mp hb).2).trans
    (div_le_self zero_le_one (by exact_mod_cast Nat.totient_pos.mpr hr))
  have h : ‖prefixSum j r b β‖ ≤ 2*j * (2 * Real.log (3 * (N:ℝ))) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2 * Real.log (3 * (N:ℝ))) ?_).trans_eq ?_)
    · intro n hn
      obtain ⟨hn1,hnj⟩ := mem_Icc.mp hn
      have hp : (0:ℝ) < n := by exact_mod_cast hn1
      obtain ⟨hw,hw'⟩ := weight_mem hj1 n
      rw [norm_mul, norm_mul, Ar.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hw]
      refine (mul_le_of_le_one_right (norm_nonneg _) hw').trans ?_
      rw [addWeight]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Ar.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      have hle : (n:ℝ) ≤ 3*N := by exact_mod_cast (show n ≤ 3*N by omega)
      linarith only [hL,hc,vonMangoldt_le_log (n := n),
        Real.log_le_log hp hle]
    · rw [support,Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hu' : (j:ℝ) ≤ 8*N.sqrt := by exact_mod_cast hu
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  calc
    _ = 16 * Real.log (3 * (N:ℝ))^2 * j * j := by ring
    _ ≤ 16 * Real.log (3 * (N:ℝ))^2 * (8*N.sqrt) * j := by gcongr
    _ = 128 * Real.log (3 * (N:ℝ))^2 * N.sqrt * j := by ring
    _ ≤ _ := by gcongr; norm_num

theorem prefix_bound (hg : PrimitiveGRH) (hN : 16 ≤ N)
    (hr : 1 ≤ r) (hu : r ≤ 2*N.sqrt) (hb : b ∈ residues r)
    (hβ : |β| ≤ 1 / (2 * (N.sqrt:ℝ) * r)) (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
    ‖prefixSum j r b β‖^2 ≤ 10^54 * Real.log (3 * (N:ℝ))^2 * N.sqrt * j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j ≤ 8*N.sqrt
    · exact small_prefix hj hN hr hb β hjN h
    have hQ : 4 ≤ N.sqrt := Nat.le_sqrt.mpr hN
    have ht : 16 ≤ j/2 := by omega
    have h1 := ih (j/2) (by omega) (by omega) (by omega)
    have h2 := piece_bound hg hN ht (by omega : j/2 ≤ j) (by omega) hjN hr hu (by omega)
      (mem_range.mp (mem_filter.mp hb).1) hβ
    rw [← prefix_diff ht (by omega : j/2 ≤ j) (by omega)] at h2
    have hd := norm_le_norm_sub_add (prefixSum j r b β) (prefixSum (j/2) r b β)
    refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans ?_
    have hp : (2:ℝ) * ↑(j/2 : ℕ) ≤ j := by exact_mod_cast Nat.mul_div_le j 2
    have ht' : 0 ≤ Real.log (3 * (N:ℝ))^2 * N.sqrt := by positivity
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hp ht',
      mul_nonneg ht' (Nat.cast_nonneg (α := ℝ) j),
      sq_nonneg (2 * ‖prefixSum j r b β - prefixSum (j/2) r b β‖ - ‖prefixSum (j/2) r b β‖)]

end
end GRHApex.Flat
