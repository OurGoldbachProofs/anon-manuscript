import ErdosHajnalBlockadesAndSixVertexSystems.EhbFTeeth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {v : V} {F D : Finset V} {τ : ℝ} {m : ℕ}

theorem half_scale (ht : 0 < τ) (ht' : τ ≤ 1 / 2) {n : ℕ} (h : m ≤ 2 * n) :
    (m : ℝ) ^ τ ≤ 2 * (n : ℝ) ^ τ := by
  have hl : (m : ℝ) ≤ 2 * n := by exact_mod_cast h
  calc
    _ ≤ ((2 : ℝ) * n) ^ τ := Real.rpow_le_rpow (by positivity) hl ht.le
    _ = (2 : ℝ) ^ τ * (n : ℝ) ^ τ := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (show τ ≤ 1 from ht'.trans (by norm_num))) (by positivity)

theorem tooth_charge [Finite V] [DecidableEq V] (ht : 0 < τ) (ht' : τ ≤ 1 / 2)
    (hf : InducedFree (SimpleGraph.cycleGraph 5) G)
    (hc : Gᶜ.IsClique F) (hv : ∀ a ∈ F, G.Adj v a) (hd : ∀ b ∈ D, Gᶜ.Adj v b)
    (vol : ∀ a ∈ F, m ≤ 2 * (tooth G F D a).card)
    (crit : ∀ S ⊆ D, ∃ I ⊆ S, Gᶜ.IsClique I ∧ (S.card : ℝ)^τ ≤ (G.cliqueNum : ℝ)*I.card) :
    (F.card : ℝ) * (m : ℝ) ^ τ ≤ 2 * ((G.cliqueNum : ℝ) * G.indepNum) := by
  have sub (a : V) : tooth G F D a ⊆ D := fun _ h => (tooth_spec h).1
  let I := fun a => Classical.choose (crit _ (sub a))
  have hi (a : V) := Classical.choose_spec (crit _ (sub a))
  have hsum := tooth_union_bound hf hc hv hd I (fun a _ => (hi a).1) (fun a _ => (hi a).2.1)
  have hi' : ∑ a ∈ F, ((I a).card : ℝ) ≤ G.indepNum := by exact_mod_cast hsum
  calc
    _ = ∑ _a ∈ F, (m : ℝ) ^ τ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ F, 2 * (G.cliqueNum : ℝ) * (I a).card := by
      apply Finset.sum_le_sum
      intro a ha
      rw [mul_assoc]
      exact (half_scale ht ht' (vol _ ha)).trans
        (mul_le_mul_of_nonneg_left (hi a).2.2 (by norm_num))
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hi' (by positivity)

theorem covered_volume [Finite V] [DecidableEq V] (ht : 0 < τ) (ht' : τ ≤ 1 / 2)
    (hf : InducedFree (SimpleGraph.cycleGraph 5) G)
    (hc : Gᶜ.IsClique F) (hv : ∀ a ∈ F, G.Adj v a) (hd : ∀ b ∈ D, Gᶜ.Adj v b)
    (hm : 0 < m) (cap : ∀ a ∈ F, (rowIn G a D).card ≤ m)
    (vol : ∀ a ∈ F, m ≤ 2 * (tooth G F D a).card)
    (crit : ∀ S ⊆ D, ∃ I ⊆ S, Gᶜ.IsClique I ∧ (S.card : ℝ)^τ ≤ (G.cliqueNum : ℝ)*I.card) :
    ((coveredBy G F D).card : ℝ) ≤
      2 * ((G.cliqueNum : ℝ) * G.indepNum) * (m : ℝ) ^ (1 - τ) := by
  calc
    _ ≤ (F.card : ℝ) * m := by exact_mod_cast coveredBy_cap cap
    _ = (F.card : ℝ) * (m : ℝ) ^ τ * (m : ℝ) ^ (1 - τ) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (tooth_charge ht ht' hf hc hv hd vol crit)
      (by positivity)

end Ehb
