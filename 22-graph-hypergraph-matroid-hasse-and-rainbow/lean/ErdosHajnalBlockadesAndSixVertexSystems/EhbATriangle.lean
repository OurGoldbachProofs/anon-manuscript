import ErdosHajnalBlockadesAndSixVertexSystems.EhbAExponent
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAComplete

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

theorem pentagon_power : (5 : ℝ) ^ pentagonExponent = 2 := by
  unfold pentagonExponent
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _
    (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 5))), Real.exp_log (by norm_num)]

theorem order_at_most_five {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 5) :
    (Fintype.card V : ℝ) ^ pentagonExponent ≤ homNum G := by
  by_cases h : Fintype.card V ≤ 1
  · have hle := small_order_power G h 1
    rw [pow_one] at hle
    apply le_trans _ (Nat.cast_le.mpr hle)
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hz | hp
    · rw [hz, Nat.cast_zero, Real.zero_rpow pentagon_positive.ne']
    · rw [le_antisymm h hp, Nat.cast_one, Real.one_rpow]
  · have h2 := homNum_two G (lt_of_not_ge h)
    calc
      _ ≤ (5 : ℝ) ^ pentagonExponent :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) pentagon_positive.le
      _ = 2 := pentagon_power
      _ ≤ _ := by exact_mod_cast (show 2 ≤ homNum G from h2)

theorem triangle_exponent_attained :
    HasEHWith (SimpleGraph.completeGraph (Fin 3)) pentagonExponent := by
  refine ehWith_iff_num.mpr ⟨pentagon_positive, ?_⟩
  intro V inst G hf
  by_cases hn : Fintype.card V ≤ 5
  · exact order_at_most_five G hn
  have hs : (2 + 2).choose 2 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact le_trans (by decide : (2 + 2).choose 2 ≤ 6) (by omega)
  have hα := ramsey_large (clique_free_iff_induced.mpr hf) (by decide) hs
  rw [Nat.card_eq_fintype_card, Nat.cast_ofNat] at hα
  rw [homNum_eq]
  exact (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ Fintype.card V by omega)) pentagon_lt_half.le).trans
      (hα.trans (Nat.cast_le.mpr (le_max_right _ _)))

/-- Exact optimum with unit multiplicative constant at every finite order.
This optimum differs from the asymptotic triangle-free estimate. -/
theorem triangle_exponent_optimal :
    IsGreatest {c : ℝ | HasEHWith (SimpleGraph.completeGraph (Fin 3)) c}
      (Real.log 2 / Real.log 5) :=
  ⟨triangle_exponent_attained, fun _ h => triangle_exponent_le h⟩

end Ehb
