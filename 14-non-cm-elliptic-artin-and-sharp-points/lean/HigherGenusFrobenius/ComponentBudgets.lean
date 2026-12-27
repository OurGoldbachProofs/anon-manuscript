import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherGenusFrobenius.ComponentBudgets

theorem compositum_test {K E : Type} [Field K] [Field E] [Algebra K E]
    (L C : IntermediateField K E) [IsGalois K L]
    [FiniteDimensional K L] [FiniteDimensional K C] :
    L ⊓ C = ⊥ ↔ Module.finrank K ↥(L ⊔ C) = Module.finrank K L * Module.finrank K C := by
  rw [← IntermediateField.LinearDisjoint.iff_inf_eq_bot]
  exact ⟨fun h => h.finrank_sup, fun h => .of_finrank_sup h⟩

theorem simultaneous_lift {G H J : Type} [Fintype G] [Fintype H] [Fintype J]
    (r : G → H × J) (h : Function.Injective r)
    (d : Fintype.card G = Fintype.card H * Fintype.card J) (a : H) (b : J) :
    ∃! g, r g = (a,b) := by
  have hb := (Fintype.bijective_iff_injective_and_card r).mpr
    ⟨h, by rw [d, Fintype.card_prod]⟩
  obtain ⟨g,hg⟩ := hb.2 (a,b)
  exact ⟨g,hg,fun _ hx => h (hx.trans hg.symm)⟩

theorem incompatible {G H J Q : Type} (p : G → H) (q : G → J)
    (u : H → Q) (v : J → Q) (h : ∀ g, u (p g) = v (q g))
    (a : H) (b : J) (bad : u a ≠ v b) :
    ¬ ∃ g, p g = a ∧ q g = b := by
  rintro ⟨g,rfl,rfl⟩
  exact bad (h g)

theorem common_character {G H : Type} [Group G] [Group H]
    (π : G →* H) (ψ : H →* ℂ) (hs : Function.Surjective π)
    (hn : ∃ x, ψ x ≠ 1) : ∃ g, (ψ.comp π) g ≠ 1 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨g,rfl⟩ := hs x
  exact ⟨g,hx⟩

theorem radix_budget (r s : ℕ) (X α : ℝ) (hx : 0 < X) :
    (2:ℝ)^r * 3^s ≤ X^α ↔
    (r:ℝ) * Real.log 2 + (s:ℝ) * Real.log 3 ≤ α * Real.log X := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hx]

theorem bit_limit (r : ℕ) (X α : ℝ) (hx : 0 < X) :
    (2:ℝ)^r ≤ X^α ↔ (r:ℝ) ≤ α * Real.log X / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  simpa using radix_budget r 0 X α hx

theorem radical_budget {ι : Type} (s : Finset ι) (p : ι → ℝ) (X β : ℝ)
    (hp : ∀ i ∈ s, 0 < p i) :
    Real.log (∏ i ∈ s, p i) ≤ X^β ↔ (∑ i ∈ s, Real.log (p i)) ≤ X^β := by
  rw [Real.log_prod (fun i hi => (hp i hi).ne')]

theorem radical_cap {ι : Type} (s : Finset ι) (p : ι → ℝ) (X β H : ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hb : ∀ i ∈ s, p i ≤ H)
    (hc : s.card * Real.log H ≤ X^β) : Real.log (∏ i ∈ s, p i) ≤ X^β := by
  rw [radical_budget s p X β hp]
  exact (Finset.sum_le_sum (s := s) (g := fun _ => Real.log H)
    (fun i hi => Real.log_le_log (hp i hi) (hb i hi))).trans (by simpa using hc)

theorem occurrence (N h τ count : ℝ) (hn : 0 < N) (hh : 0 < h) (ht : τ < 1)
    (est : |count / (N/h) - 1| ≤ τ) : 0 < count := by
  have hp : 0 < count / (N/h) := by linarith [(abs_le.mp est).1]
  exact (div_pos_iff_of_pos_right (div_pos hn hh)).mp hp

theorem tail_loss {ι : Type} (bad : Finset ι) (lost : ι → ℝ)
    (main h total : ℝ) (hh : 0 < h) (hm : 0 < main)
    (empty : ∀ a ∈ bad, main/h ≤ lost a)
    (cap : (∑ a ∈ bad, lost a) ≤ total) :
    (bad.card : ℝ) / h ≤ total / main := by
  have u := (Finset.sum_le_sum empty).trans cap
  rw [Finset.sum_const, nsmul_eq_mul] at u
  rw [div_le_div_iff₀ hh hm]
  rw [← mul_div_assoc, div_le_iff₀ hh] at u
  exact u

theorem intersection_factor (n m common : ℕ) (h : common ≠ 0)
    (degree : ℕ) (hd : degree*common = n*m) :
    degree = n*m/common := by
  rw [← hd, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h)]

end HigherGenusFrobenius.ComponentBudgets
