module

public import GRHApex.PrimePairLogs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open Finset GRHPillars GRHDeepExt GRHDeep.Binary Filter
open scoped Classical Topology

def pairExceptions (X : ℕ) (ε : ℝ) : Finset ℕ :=
  (evenPrefix X).filter fun m => ε < pairError m

namespace Full

def Variance (k : ℕ) (C : ℝ) : Prop :=
  ∀ X : ℕ, 16 ≤ X → ∑ m ∈ evenPrefix X, (ψ₂ m - singularSeries m * m)^2 ≤
    C * Real.sqrt X * (X:ℝ)^2 * Real.log (3 * (X:ℝ))^k

def largeError (X : ℕ) (η : ℝ) : Finset ℕ :=
  (evenPrefix X).filter fun m => 16 ≤ m ∧ η * m < |ψ₂ m - singularSeries m * m|

variable {k : ℕ} {C ε η : ℝ}

/-- A quarter-scale recursion sums the square-root bounds for all targets. -/
theorem large_error_bound (hC : 0 < C) (hv : Variance k C) (hη : 0 < η)
    (X : ℕ) (hx : 1 ≤ X) :
    ((largeError X η).card : ℝ) ≤ (32*C/η^2) * scale k X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
    have hp : (0:ℝ) < X := by linarith
    have hs := scale_one k hx'
    by_cases h16 : 16 ≤ X
    · let U := (largeError X η).filter fun m => X/4 < m
      have hU : U ⊆ evenPrefix X := (filter_subset _ _).trans (filter_subset _ _)
      have hcost : (U.card : ℝ) ≤ (16*C/η^2) * scale k X := by
        apply le_of_mul_le_mul_right _ (show 0 < (η * (X:ℝ)/4)^2 by positivity)
        refine le_trans ?_ ((hv X h16).trans_eq (by unfold scale; field_simp; ring))
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _))
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun m hm => ?_
        obtain ⟨ht,hu⟩ := mem_filter.mp hm
        have hl : (X:ℝ) ≤ 4*m := by exact_mod_cast (show X ≤ 4*m by omega)
        rw [← sq_abs (ψ₂ m - _)]
        exact pow_le_pow_left₀ (by positivity) ((show η * X / 4 ≤ η * m by
          linarith only [mul_le_mul_of_nonneg_left hl hη.le]).trans (mem_filter.mp ht).2.2.le) 2
      have hsplit : largeError X η ⊆ largeError (X/4) η ∪ U := by
        intro m hm
        rcases le_or_gt m (X/4) with h|h
        · obtain ⟨h0,h1⟩ := mem_filter.mp hm
          obtain ⟨h2,h3⟩ := mem_filter.mp h0
          exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_Icc.mpr ⟨(mem_Icc.mp h2).1,h⟩,h3⟩,h1⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)
      have hr : scale k ↑(X/4 : ℕ) ≤ scale k X / 2 := by
        have hx4 : (1:ℝ) ≤ ↑(X/4 : ℕ) := by exact_mod_cast (show 1 ≤ X/4 by omega)
        have hlog := GRHApplications.Linnik.one_le_log_three_mul hx4
        have hroot : Real.sqrt ↑(X/4 : ℕ) ≤ Real.sqrt X / 2 := by
          rw [Real.sqrt_le_iff, div_pow, Real.sq_sqrt hp.le]
          refine ⟨by positivity,?_⟩
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self X 4
        unfold scale
        rw [mul_div_right_comm]
        gcongr
        exact Nat.div_le_self X 4
      have hi := (ih (X/4) (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left hr (by positivity))
      refine (show ((largeError X η).card:ℝ) ≤ ((largeError (X/4) η).card:ℝ) + U.card by
        exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)).trans ?_
      exact (add_le_add hi hcost).trans_eq (by ring)
    · have he : largeError X η = ∅ := by
        apply eq_empty_of_forall_notMem
        intro m hm
        obtain ⟨ha,hb,_⟩ := mem_filter.mp hm
        exact h16 (hb.trans (mem_Icc.mp (mem_filter.mp ha).1).2)
      rw [he, card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) (by linarith)

/-- The small targets are charged once, before the dyadic summation.
All error thresholds are explicit. -/
theorem ordinary_bound (hC : 1 ≤ C) (hv : Variance k C) (hk : 2 ≤ k)
    (hε : 0 < ε) (X : ℕ) (hx : 256 ≤ X) (he : ε ≤ Real.log (3 * (X:ℝ)))
    (hcut : 2 * logCutoff ε ≤ Real.log X) :
    ((pairExceptions X ε).card:ℝ) ≤ (2049*C/ε^2) * scale k X := by
  have hx' : (256:ℝ) ≤ X := by exact_mod_cast hx
  have h1 : 1 ≤ X := by omega
  have hroot : (16:ℝ) ≤ Real.sqrt X :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hsub : pairExceptions X ε ⊆ Icc 1 ⌊Real.sqrt X⌋₊ ∪ largeError X (ε/8) := by
    intro m hm
    obtain ⟨h0,ht⟩ := mem_filter.mp hm
    obtain ⟨hp,heven⟩ := mem_filter.mp h0
    rcases le_or_gt (m:ℝ) (Real.sqrt X) with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hp).1,Nat.le_floor h⟩)
    have h16 : 16 ≤ m := by exact_mod_cast hroot.trans h.le
    refine mem_union_right _ (mem_filter.mpr ⟨h0,h16,lt_of_not_ge fun hh => ?_⟩)
    apply ht.not_ge (remove_logs heven (by omega) hε _ hh)
    have hc := Real.log_le_log (show 0 < Real.sqrt X by linarith) h.le
    rw [Real.log_sqrt (by positivity)] at hc
    linarith
  have hau : ((Icc 1 ⌊Real.sqrt X⌋₊).card:ℝ) ≤ C/ε^2 * scale k X := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hL := GRHApplications.log_scale h1
    have hε2 := (pow_le_pow_left₀ hε.le he 2).trans (pow_le_pow_right₀ hL hk)
    have hc : 1 ≤ C/ε^2 * Real.log (3 * (X:ℝ))^k := by
      rw [div_mul_eq_mul_div,one_le_div (by positivity)]
      exact hε2.trans (le_mul_of_one_le_left (by positivity) hC)
    refine (Nat.floor_le (Real.sqrt_nonneg _)).trans ?_
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) hc).trans_eq (by unfold scale; ring)
  have hh := large_error_bound (zero_lt_one.trans_le hC) hv (show 0 < ε/8 by positivity) X h1
  refine (show ((pairExceptions X ε).card:ℝ) ≤ ((Icc 1 ⌊Real.sqrt X⌋₊).card:ℝ) +
    (largeError X (ε/8)).card by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)).trans ?_
  exact (add_le_add hau hh).trans_eq (by field_simp; ring)

theorem eventual_bound (hC : 1 ≤ C) (hv : Variance k C) (hk : 2 ≤ k) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((pairExceptions X ε).card:ℝ) ≤ (2049*C/ε^2) * scale k X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 256, ht.eventually (eventually_ge_atTop ε),
    ht.eventually (eventually_ge_atTop (2 * logCutoff ε))] with X hx he hc
  exact ordinary_bound hC hv hk hε X hx (he.trans (Real.log_le_log (by positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) X]))) hc

end Full

theorem goldbach_exceptions_five (hg : PrimitiveGRH) {ε : ℝ} (hε : 0 < ε) (X : ℕ)
    (hx : 256 ≤ X) (he : ε ≤ Real.log (3 * (X:ℝ))) (hc : 2 * logCutoff ε ≤ Real.log X) :
    ((pairExceptions X ε).card:ℝ) ≤
      (2049 * 10^44 / ε^2) * (Real.sqrt X * Real.log (3 * (X:ℝ))^5) :=
  Full.ordinary_bound (by norm_num) (goldbach_prefix_variance hg) (by decide) hε X hx he hc

end
end GRHApex
