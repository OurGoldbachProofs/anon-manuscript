import PosetBalanceOneThird.PboFence
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section

theorem vote_total {α : Type*} [PartialOrder α] [DecidableEq α] {s : Finset α}
    {x y : α} (hx : x ∈ s) (hne : x ≠ y) :
    votes s x y + votes s y x = (orders s).card := by
  have he : ((orders s).filter fun l => ¬ l.idxOf x < l.idxOf y) =
      (orders s).filter fun l => l.idxOf y < l.idxOf x := by
    apply Finset.filter_congr
    intro l hl
    have hm := ((mem_orders.mp hl).1 x).mpr hx
    have hv : l.idxOf x ≠ l.idxOf y := fun e => hne ((List.idxOf_inj hm).mp e)
    omega
  unfold votes
  rw [← he, Finset.card_filter_add_card_filter_not]

theorem fence_total (p m n : ℕ) :
    (orders (fence p (m+n+2))).card =
      Nat.fib (m+1) * Nat.fib (n+1) + Nat.fib (m+2) * Nat.fib (n+2) := by
  rw [fence_card,show m+n+2+1 = m+1+(n+1)+1 by omega,Nat.fib_add]

theorem fence_minor (p m n : ℕ) :
    minority (fence p (m+n+2)) (tile (p+m+1)) (tile (p+m)) =
      Nat.fib (m+1) * Nat.fib (n+1) := by
  have he : tile (p+m+1) ∈ fence p (m+n+2) :=
    (mem_fence _ _ _).mpr ⟨_,by omega,by omega,rfl⟩
  have e := vote_total he (y := tile (p+m)) (by simp [tile_eq])
  rw [fence_total,fence_inverse] at e
  have hl := Nat.mul_le_mul (Nat.fib_le_fib_succ (n := m+1)) (Nat.fib_le_fib_succ (n := n+1))
  rw [minority,fence_inverse,Nat.add_left_cancel e,min_eq_left hl]

def localBalance (m n : ℕ) : ℝ :=
  (minority (fence 0 (m+n+2)) (tile (0+m+1)) (tile (0+m)) : ℝ) /
    (orders (fence 0 (m+n+2))).card

def consecutive (m : ℕ) : ℝ := (Nat.fib (m+2) : ℝ) / Nat.fib (m+1)

def barrier : ℝ := (5 - Real.sqrt 5) / 10

theorem fib_strict (m : ℕ) : (0 : ℝ) < Nat.fib (m+1) :=
  Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos m))

theorem local_formula (m n : ℕ) :
    localBalance m n = (1 + consecutive m * consecutive n)⁻¹ := by
  rw [localBalance,fence_minor,fence_total]
  push_cast
  have a := fib_strict m
  have b := fib_strict n
  have c := fib_strict (m+1)
  have d := fib_strict (n+1)
  unfold consecutive
  rw [← one_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  field_simp

theorem consecutive_limit :
    Filter.Tendsto consecutive Filter.atTop (nhds Real.goldenRatio) := by
  have hh : |Real.goldenConj| < 1 := by
    rw [abs_lt]; exact ⟨Real.neg_one_lt_goldenConj,Real.goldenConj_neg.trans zero_lt_one⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hh
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (ht.comp (Filter.tendsto_add_atTop_nat 1))
  intro m
  have hp := fib_strict m
  have hu : (1 : ℝ) ≤ Nat.fib (m+1) := by
    exact_mod_cast (show 1 ≤ Nat.fib (m+1) from Nat.fib_pos.mpr (Nat.succ_pos m))
  rw [Real.dist_eq,consecutive,div_sub' hp.ne',mul_comm _ Real.goldenRatio,Real.fib_succ_sub_goldenRatio_mul_fib,
    abs_div,abs_of_pos hp,abs_pow]
  exact div_le_self (by positivity) hu

theorem barrier_value : (1 + Real.goldenRatio * Real.goldenRatio)⁻¹ = barrier := by
  rw [← sq,Real.goldenRatio_sq,barrier,Real.goldenRatio]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  field_simp
  nlinarith

/-- Both distances to the endpoints have to diverge. -/
theorem bulk_limit (l r : ℕ → ℕ) (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i => localBalance (l i) (r i)) Filter.atTop (nhds barrier) := by
  simp only [local_formula]
  rw [← barrier_value]
  exact (((consecutive_limit.comp hl).mul (consecutive_limit.comp hr)).const_add 1).inv₀
    (by have := Real.goldenRatio_pos; positivity)

theorem boundary_limit :
    Filter.Tendsto (localBalance 0) Filter.atTop (nhds ((3 - Real.sqrt 5) / 2)) := by
  have he : consecutive 0 = 1 := by simp [consecutive]
  have e : (1 + Real.goldenRatio)⁻¹ = (3 - Real.sqrt 5) / 2 := by
    rw [Real.goldenRatio]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    field_simp
    nlinarith
  rw [← e]
  simpa only [funext (local_formula 0),he,one_mul] using
    (consecutive_limit.const_add 1).inv₀ (by have := Real.goldenRatio_pos; positivity)

theorem barrier_separation :
    (3 : ℝ) / 11 < barrier ∧ barrier < 277 / 1000 ∧ (277 : ℝ) / 1000 < 1 / 3 ∧
    (1 : ℝ) / 3 < (3 - Real.sqrt 5) / 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  unfold barrier
  constructor
  · nlinarith
  exact ⟨by nlinarith,by norm_num,by nlinarith⟩

theorem fixed_window_obstruction (c : ℝ) (hc : barrier < c) (w : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ i ≤ w, localBalance (n+i) (n+(w-i)) < c := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, ∀ i ∈ Finset.range (w+1),
      localBalance (n+i) (n+(w-i)) < c := by
    apply (Filter.eventually_all_finset _).mpr
    intro i _
    exact (bulk_limit _ _ (Filter.tendsto_add_atTop_nat i)
      (Filter.tendsto_add_atTop_nat (w-i))).eventually_lt_const hc
  exact h.mono fun _ hn i hi => hn i (Finset.mem_range.mpr (by omega))

end
end PosetBalanceOneThird
