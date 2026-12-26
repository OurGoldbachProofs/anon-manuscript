module

public import GRHCanon.PrimitiveEnvelope

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.RootSieve
noncomputable section
open Finset Real
open scoped Classical

variable {p a : ℕ} {S A : Finset ℕ} {w : ℕ → ℝ} {M E z : ℝ}
  {θ : ℕ → DirichletCharacter ℂ p}

theorem bad_energy (hθ : Orders θ S) (ha : a ∈ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A S w M E)
    (hE : 0 ≤ E) (z : ℝ) :
    (∑ n ∈ A, w n * bad θ a n * poly θ S (cap z) n ^ 2) ≤
      (∑ T ∈ (S.erase a).powerset, diff z a T ^ 2 * variance T) * (1 / a : ℝ) * M +
        exp z ^ 2 * E := by
  let U := S.erase a
  have he : insert a U = S := insert_erase ha
  have hu : a ∉ U := notMem_erase _ _
  have hs : ∀ i ∈ S, Nat.Prime i := fun i hi => (hθ i hi).1
  have hs' : ∀ i ∈ U, Nat.Prime i := fun i hi => hs i (erase_subset _ _ hi)
  have hdiff := fun T (ht : T ∈ U.powerset) => diff_bounds hu z ht
  have he' : (∑ n ∈ A, w n * bad θ a n * poly θ S (cap z) n ^ 2) =
      ∑ n ∈ A, w n * bad θ a n * poly θ U (diff z a) n ^ 2 := by
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : θ a n = 1
    · rw [← he, poly_bad hu _ _ hn]; rfl
    · simp [bad, hn]
  have hw' := bad_bound (show Orders θ (insert a U) by rwa [he]) hu hA
    (show Accurate p A (insert a U) w M E by rwa [he])
  have hh := energy (hθ.subset (erase_subset a S)) hA hw' (diff z a)
    (fun T ht => (hdiff T ht).1)
  rw [he']
  refine (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hh)).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
  · have hc : (∑ T ∈ U.powerset, diff z a T) ≤ exp z :=
      (sum_le_sum fun T ht => (hdiff T ht).2.1).trans (cap_sum hs' z)
    have hd : 0 ≤ ∑ T ∈ U.powerset, diff z a T := sum_nonneg fun T ht => (hdiff T ht).1
    gcongr

/-- A lower sieve for avoiding prime-index subgroups. The square of the
logarithmically tapered polynomial is positive somewhere off their union. -/
theorem avoid (hθ : Orders θ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A S w M E)
    (hw' : ∀ n ∈ A, 0 ≤ w n) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hz : 320 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp z)
    (herr : (S.card + 1:ℝ) * exp z ^ 2 * E < M) :
    ∃ n ∈ A, ∀ a ∈ S, θ a n ≠ 1 := by
  by_contra! h
  have hs : ∀ i ∈ S, Nat.Prime i := fun i hi => (hθ i hi).1
  have h₀ : (∑ n ∈ A, w n * poly θ S (cap z) n ^ 2) ≤
      ∑ a ∈ S, ∑ n ∈ A, w n * bad θ a n * poly θ S (cap z) n ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨a,ha,he⟩ := h n hn
    have hn' (i : ℕ) (_hi : i ∈ S) :
        0 ≤ w n * bad θ i n * poly θ S (cap z) n ^ 2 := by
      have hpos : 0 ≤ bad θ i n := by unfold bad; split <;> norm_num
      exact mul_nonneg (mul_nonneg (hw' n hn) hpos) (sq_nonneg _)
    simpa only [bad,ite_eq_left he,mul_one] using single_le_sum hn' ha
  have h₁ := h₀.trans (sum_le_sum fun a ha => bad_energy hθ ha hA hw hE z)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at h₁
  have h₂ := abs_le.mp (energy hθ hA hw (cap z) (fun T _ => cap_nonneg _ _)) |>.1
  have h₃ : (∑ T ∈ S.powerset, cap z T)^2 * E ≤ exp z ^ 2 * E := by
    have hnn : 0 ≤ ∑ T ∈ S.powerset, cap z T := sum_nonneg fun T _ => cap_nonneg _ _
    have := cap_sum hs z
    gcongr
  have h₄ := mul_le_mul_of_nonneg_right (drop_margin hs hz hc) hM
  unfold second dropCost at h₄
  linarith only [h₁,h₂,h₃,h₄,herr]

end
end GRHCanon.RootSieve
