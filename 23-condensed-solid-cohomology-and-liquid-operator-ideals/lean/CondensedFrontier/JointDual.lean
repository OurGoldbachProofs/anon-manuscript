import CondensedFrontier.JointRank

/-! No strict improvement of the rectangular layer budget. The moment
identity is required only on the finitely many random products, not on
all matrices. A layer may also be a rank correction on the whole space. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace CondensedFrontier.Rectangular
open Finset CondensedDeepExt.C3Mobius

variable {q n b l y m : ℕ} {a : ℝ}

lemma one_layer (hq : 11 ≤ q) (ha : 7/18 ≤ a) (hnb : n ≤ b)
    (hly : l ≤ y) (hn : l ≤ n) (hb : y ≤ b) :
    (q:ℝ)^((1-a)*n*b) * |functional q (level n b) (sample q l y m)| ≤
    factor (level n b) n * (q:ℝ)^(tariff n b l y m a) := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hp := zero_lt_one.trans_le h
  have hf : 0 ≤ factor (level n b) n := by unfold factor; positivity
  rcases support (k := level n b) (m := m) hq hly with hz|⟨hl,hm,hu⟩
  · rw [hz,abs_zero,mul_zero]
    positivity
  have hfactor : factor (level n b) l ≤ factor (level n b) n := by
    unfold factor
    gcongr
  have he := degree ha hnb hl hn (hl.trans hly) hb hm
  have he' := Real.rpow_le_rpow_of_exponent_le h he
  rw [Real.rpow_add hp,Real.rpow_natCast] at he'
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul hfactor he' (by positivity) hf

theorem no_saving {ι : Type*} [Fintype ι]
    (hq : 11 ≤ q) (ha : 7/18 ≤ a) (hnb : n ≤ b)
    (hb : 2*factor (level n b) n ≤ q)
    (l y m : ι → ℕ) (c : ι → ℝ)
    (hd : ∀ i, l i ≤ y i ∧ l i ≤ n ∧ y i ≤ b)
    (he : ∀ j ≤ level n b, ∑ i, c i * sample q (l i) (y i) (m i) j =
      sample q n b 0 j) :
    (q:ℝ)^((1-a)*n*b) ≤ 2 * factor (level n b) n *
      ∑ i, |c i| * (q:ℝ)^(tariff n b (l i) (y i) (m i) a) := by
  let k := level n b
  have hk : k ≤ n := level_le _ _
  have hh := detects hq hk (hk.trans hnb) hb
  have hs : functional q k (sample q n b 0) =
      ∑ i, c i * functional q k (sample q (l i) (y i) (m i)) := by
    unfold functional
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← he j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hs] at hh
  have hl := hh.trans (le_abs_self _ |>.trans (abs_sum_le_sum_abs _ _))
  have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ (q:ℝ)^((1-a)*n*b) by positivity)
  rw [mul_sum] at hp
  have hu : (q:ℝ)^((1-a)*n*b) * (1/2) ≤ factor k n *
      ∑ i, |c i| * (q:ℝ)^(tariff n b (l i) (y i) (m i) a) := by
    refine hp.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,mul_left_comm,mul_left_comm (factor k n)]
    exact mul_le_mul_of_nonneg_left
      (one_layer hq ha hnb (hd i).1 (hd i).2.1 (hd i).2.2) (abs_nonneg _)
  change (q:ℝ)^((1-a)*n*b) ≤ 2*factor k n*_
  linarith only [hu]

end CondensedFrontier.Rectangular
