import ErdosHajnalBlockadesAndSixVertexSystems.EhbFCharge
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {v : V}
  {C D : Finset V} {τ : ℝ} {m : ℕ}

theorem half_decay (ht' : τ ≤ 1 / 2) (m : ℕ) :
    ((m / 2 : ℕ) : ℝ) ^ (1 - τ) ≤ 3 / 4 * (m : ℝ) ^ (1 - τ) := by
  have hh : ((m / 2 : ℕ) : ℝ) ≤ 1 / 2 * (m : ℝ) := by
    rw [one_div, le_inv_mul_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
  have ht : 1 / 2 ≤ 1 - τ := by linarith
  have he : (1 / 2 : ℝ) ^ (1 - τ) ≤ 3 / 4 := by
    apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) ht).trans
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    norm_num
  calc
    _ ≤ (1 / 2 * (m : ℝ)) ^ (1 - τ) :=
      Real.rpow_le_rpow (by positivity) hh (le_trans (by norm_num) ht)
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

theorem empty_cover (hit : ∀ b ∈ D, ∃ a ∈ C, G.Adj a b)
    (cap : ∀ a ∈ C, (rowIn G a D).card ≤ 0) : D = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨a, ha, e⟩ := hit b hb
  exact (Finset.card_pos.mpr ⟨b, rowIn_spec.mpr ⟨hb, e⟩⟩).not_ge (cap a ha)

/-- Charge all covered vertices to stable subsets of exclusive teeth,
then repeat on the uncovered vertices with row cap rounded down by half. -/
theorem cover_stable [Fintype V] (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hf : InducedFree (SimpleGraph.cycleGraph 5) G) (hc : Gᶜ.IsClique C)
    (hv : ∀ a ∈ C, G.Adj v a) (hd : ∀ b ∈ D, Gᶜ.Adj v b)
    (hit : ∀ b ∈ D, ∃ a ∈ C, G.Adj a b) (cap : ∀ a ∈ C, (rowIn G a D).card ≤ m)
    (crit : ∀ S ⊆ D, ∃ I ⊆ S, Gᶜ.IsClique I ∧ (S.card : ℝ)^τ ≤ (G.cliqueNum : ℝ)*I.card) :
    (D.card : ℝ) ≤ 128 * ((G.cliqueNum : ℝ)*G.indepNum) * (m:ℝ)^(1-τ) := by
  classical
  induction m using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [empty_cover hit cap, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨F, hF, hvol, hnext⟩ := half_comb G C D m
    have hmain := covered_volume ht ht' hf (F := F) (Set.Pairwise.mono (show (F : Set V) ⊆ C from hF) hc)
      (fun a ha => hv a (hF ha)) hd hm (fun a ha => cap a (hF ha)) hvol crit
    let R := D \ coveredBy G F D
    have sub : R ⊆ D := Finset.sdiff_subset
    have hr := ih (m / 2) (by omega) (D := R) (fun _ h => hd _ (sub h))
      (fun _ h => hit _ (sub h)) hnext (fun _ h => crit _ (h.trans sub))
    have hdec := hr.trans (mul_le_mul_of_nonneg_left (half_decay ht' m) (by positivity))
    have he : (R.card : ℝ) + (coveredBy G F D).card = D.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (coveredBy_sub G F D)
    rw [← he]
    apply (add_le_add hdec hmain).trans
    have hp : 0 ≤ (G.cliqueNum : ℝ) * G.indepNum * (m : ℝ) ^ (1 - τ) := by positivity
    linarith only [hp]

end Ehb
