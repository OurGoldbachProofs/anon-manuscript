module

public import GRHCanon.PrimitiveCharacters

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.RootSieve
noncomputable section
open Finset
open scoped Classical

variable {p a : ℕ} {S A : Finset ℕ} {w : ℕ → ℝ} {M E : ℝ}
  {θ : ℕ → DirichletCharacter ℂ p}

def monoBlock (θ : ℕ → DirichletCharacter ℂ p) (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ i ∈ T, block θ i n

def variance (T : Finset ℕ) : ℝ := ∏ i ∈ T, 1 / ((i:ℝ)-1)

theorem Orders.subset {T : Finset ℕ} (hθ : Orders θ S) (hs : T ⊆ S) :
    Orders θ T := fun i hi => hθ i (hs hi)

theorem Accurate.shrink {T : Finset ℕ} (hw : Accurate p A S w M E) (hs : T ⊆ S) :
    Accurate p A T w M E := by
  intro ψ hψ
  apply hw
  rw [← orderOf_dvd_iff_pow_eq_one] at hψ ⊢
  exact hψ.trans (prod_dvd_prod_of_subset T S (fun i => i) hs)

theorem split_set {T : Finset ℕ} (ht : T ⊆ insert a S) :
    T ⊆ S ∨ ∃ U ⊆ S, T = insert a U := by
  by_cases h : a ∈ T
  · refine Or.inr ⟨T.erase a,fun i hi => ?_, (insert_erase h).symm⟩
    exact (mem_insert.mp (ht (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  · exact Or.inl fun i hi => (mem_insert.mp (ht hi)).resolve_left (by rintro rfl; exact h hi)

theorem mixed_moment (hθ : Orders θ S) (hA : ∀ n ∈ A, IsUnit (n : ZMod p))
    (hw : Accurate p A S w M E)
    {T U : Finset ℕ} (ht0 : T ⊆ S) (hu0 : U ⊆ S) :
    |(∑ n ∈ A, w n * monoBlock θ T n * monoBlock θ U n) -
      (if T = U then variance T * M else 0)| ≤ E := by
  induction S using Finset.induction_on generalizing w M T U with
  | empty =>
    obtain rfl := subset_empty.mp ht0
    obtain rfl := subset_empty.mp hu0
    have h := hw 1 (one_pow _)
    have he : probe A w (1 : DirichletCharacter ℂ p) = ∑ n ∈ A, w n := by
      exact sum_congr rfl fun n hn => by rw [MulChar.one_apply (hA n hn)]; simp
    rw [he, ite_eq_left rfl] at h
    simpa [monoBlock, variance] using h
  | @insert a S ha ih =>
    have hθ' := hθ.subset (subset_insert a S)
    rcases split_set ht0 with ht | ⟨T,ht,rfl⟩ <;>
      rcases split_set hu0 with hu | ⟨U,hu,rfl⟩
    · exact ih hθ' (hw.shrink (subset_insert a S)) ht hu
    · have hne : T ≠ insert a U := fun h => ha (ht (h.symm ▸ mem_insert_self _ _))
      have h := ih hθ' (block_bound hθ ha hA hw) ht hu
      simp only [ite_eq_right hne, mul_zero, ite_self] at h ⊢
      convert h using 3
      refine sum_congr rfl fun n _ => ?_
      simp only [monoBlock, prod_insert (fun h => ha (hu h))]
      ring
    · have hne : insert a T ≠ U := fun h => ha (hu (h ▸ mem_insert_self _ _))
      have h := ih hθ' (block_bound hθ ha hA hw) ht hu
      simp only [ite_eq_right hne, mul_zero, ite_self] at h ⊢
      convert h using 3
      refine sum_congr rfl fun n _ => ?_
      simp only [monoBlock, prod_insert (fun h => ha (ht h))]
      ring
    · have hn : a ∉ T := fun h => ha (ht h)
      have hn' : a ∉ U := fun h => ha (hu h)
      have he : insert a T = insert a U ↔ T = U := by
        constructor
        · intro h
          simpa only [erase_insert hn,erase_insert hn'] using congrArg (fun V => erase V a) h
        · rintro rfl; rfl
      have h := ih hθ' (square_bound hθ ha hA hw) ht hu
      simp only [he,variance,prod_insert hn] at h ⊢
      convert h using 3
      · refine sum_congr rfl fun n _ => ?_
        simp only [monoBlock, prod_insert hn, prod_insert hn']
        ring
      · split <;> ring

def poly (θ : ℕ → DirichletCharacter ℂ p) (S : Finset ℕ)
    (c : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ S.powerset, c T * monoBlock θ T n

theorem energy (hθ : Orders θ S) (hA : ∀ n ∈ A, IsUnit (n : ZMod p))
    (hw : Accurate p A S w M E)
    (c : Finset ℕ → ℝ) (hc : ∀ T ∈ S.powerset, 0 ≤ c T) :
    |(∑ n ∈ A, w n * poly θ S c n ^ 2) -
      (∑ T ∈ S.powerset, (c T)^2 * variance T) * M| ≤
        (∑ T ∈ S.powerset, c T)^2 * E := by
  let F := fun T U : Finset ℕ => ∑ n ∈ A, w n * monoBlock θ T n * monoBlock θ U n
  let D := fun T U : Finset ℕ => if T = U then variance T * M else 0
  have h1 : (∑ n ∈ A, w n * poly θ S c n ^ 2) =
      ∑ T ∈ S.powerset, ∑ U ∈ S.powerset, c T * c U * F T U := by
    simp only [poly, sq, sum_mul, mul_sum, F]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun U _ => sum_congr rfl fun n _ => ?_
    ring
  have h2 : (∑ T ∈ S.powerset, (c T)^2 * variance T) * M =
      ∑ T ∈ S.powerset, ∑ U ∈ S.powerset, c T * c U * D T U := by
    rw [sum_mul]
    refine sum_congr rfl fun T ht => ?_
    simp only [D, mul_ite, mul_zero, sum_ite_eq, ite_eq_left ht]
    ring
  rw [h1, h2]
  simp only [← sum_sub_distrib, ← mul_sub, sq, sum_mul, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T ht =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U hu => ?_))
  have htu := mul_nonneg (hc T ht) (hc U hu)
  rw [abs_mul, abs_of_nonneg htu, mul_comm (c U) (c T)]
  exact mul_le_mul_of_nonneg_left
    (mixed_moment hθ hA hw (mem_powerset.mp ht) (mem_powerset.mp hu)) htu

theorem poly_bad (ha : a ∉ S) (c : Finset ℕ → ℝ) (n : ℕ) (hn : θ a n = 1) :
    poly θ (insert a S) c n = poly θ S (fun T => c T - c (insert a T)) n := by
  rw [poly, sum_powerset_insert ha, ← sum_add_distrib, poly]
  refine sum_congr rfl fun T ht => ?_
  have h : a ∉ T := fun h => ha (mem_powerset.mp ht h)
  simp only [monoBlock, prod_insert h, block, ite_eq_left hn]
  ring

end
end GRHCanon.RootSieve
