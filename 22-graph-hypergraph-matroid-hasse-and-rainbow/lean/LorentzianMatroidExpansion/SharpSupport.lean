module
public import LorentzianMatroidExpansion.PolarTables
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

/-- On a fixed degree layer, coordinate caps imply discrete exchange.
The coefficient sizes inside the box need not coincide. -/
theorem boxExchange {I : Type} [DecidableEq I] {p : Table I} {d : ℕ}
    (cap : I → ℕ) (bound : ∀ s : Multiset I, s.card = d →
      (0 < p s ↔ ∀ a, s.count a ≤ cap a)) : MConvex d p := by
  intro s t i hs ht h₁ h₂ _
  have deficit : ∃ j, s.count j < t.count j := by
    by_contra! no
    have := Multiset.card_le_card (Multiset.le_iff_count.mpr no)
    omega
  obtain ⟨j,hj⟩ := deficit
  refine ⟨j, hj, (bound _ (by simp [hs])).mpr ?_⟩
  intro a
  by_cases ha : a = j
  · subst a
    rw [Multiset.count_cons_self]
    exact hj.trans_le ((bound t ht).mp h₂ j)
  · rw [Multiset.count_cons_of_ne ha]
    have h := (bound (i ::ₘ s) (by simp [hs])).mp h₁ a
    rw [Multiset.count_cons] at h
    omega

end

end LorentzianMatroidExpansion.Sharp
