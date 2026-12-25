module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.Statements

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section

/-- Even the restriction to primes has divergent absolute sum. -/
theorem muMoment_not_summable (Y : ℕ) :
    ¬ Summable (fun n : ℕ => muMoment 0 (Y + 1 + n)) := by
  intro h
  have hs : Summable (muMoment 0) := (summable_nat_add_iff (Y + 1)).mp
    (h.congr fun n => congrArg (muMoment 0) (Nat.add_comm _ _))
  apply Nat.Primes.not_summable_one_div
  refine (hs.abs.comp_injective Nat.Primes.coe_nat_injective).congr fun p => ?_
  simp [Function.comp, muMoment, ArithmeticFunction.moebius_apply_prime p.property, abs_div]

theorem shortDivisorAnalyticInput_false : ∀ C σ, ¬ ShortDivisorAnalyticInput C σ := by
  intro C σ h
  obtain ⟨_, ht, _⟩ := h.2 0 1 (by decide) le_rfl
  exact muMoment_not_summable 1 ht.summable

end
end GRHPillars
