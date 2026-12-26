import AlgebraicLifting.GTheorem.FlipReduction

/-! A class supported on the exceptional vertex vanishes on the small resolution if the missing face fits in its remaining slots. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise

variable {u : ℕ} {ρ : Type} [Fintype ρ]

abbrev Tests (u : ℕ) (ρ : Type) :=
  MultilinearMap (RingHom.id ℝ) (fun _ : Fin (u+1) => ρ → ℝ) ℝ

def ray (i : ρ) : ρ → ℝ := Pi.single i 1

theorem test_expand (F : Tests u ρ) (A : Fin (u+1) → ρ → ℝ)
    (j : Fin (u+1)) (w : ρ → ℝ) :
    F (update A j w) = ∑ i, w i * F (update A j (ray i)) := by
  have e : ∑ i, w i • ray i = w := by
    simp only [ray,← Pi.single_smul,smul_eq_mul,mul_one,univ_sum_single]
  conv => lhs; rw [← e]
  rw [MultilinearMap.map_update_sum]
  apply sum_congr rfl
  intro i _
  rw [MultilinearMap.map_update_smul]
  rfl

/-- Z is the set of tight facets at the chosen origin. T consists of
the evaluation vectors of translations. On a circuit, deleting any
one row allows interpolation of the remaining support numbers. -/
def Missing (Z : Finset ρ) (T : Submodule ℝ (ρ → ℝ)) (F : Tests u ρ) : Prop :=
  Z = ∅ ∨ ∃ a : Fin (u+1) → ρ, F (ray ∘ a) = 0 ∧
    ∀ j (w : ρ → ℝ), ∃ t ∈ T, ∀ i ∈ Z, i ≠ a j → t i = w i

theorem supported_zero {Z : Finset ρ} {T : Submodule ℝ (ρ → ℝ)} {F : Tests u ρ}
    (ht : ∀ t ∈ T, ∀ A j, F (update A j t) = 0)
    (ho : ∀ i ∉ Z, ∀ A j, F (update A j (ray i)) = 0)
    (hm : Missing Z T F) : F = 0 := by
  apply MultilinearMap.ext
  intro A
  change F A = 0
  rcases hm with h|⟨a,ha,he⟩
  · have e := test_expand F A 0 (A 0)
    rw [update_eq_self] at e
    rw [e]
    exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (ho i (by simp [h]) _ _)
  have aux (s : Finset (Fin (u+1))) (W : Fin (u+1) → ρ → ℝ)
      (hw : ∀ j ∉ s, W j = ray (a j)) : F W = 0 := by
    induction s using Finset.induction_on generalizing W with
    | empty =>
      rw [show W = ray ∘ a from funext fun j => hw j (notMem_empty j)]
      exact ha
    | insert j s hj ih =>
      have hz := ih (update W j (ray (a j))) (by
        intro l hl
        by_cases h : l = j
        · rw [h,update_self]
        rw [update_of_ne h,hw l (by simp [h,hl])])
      obtain ⟨t,ht',he'⟩ := he j (W j)
      have e := test_expand F W j (W j-t)
      rw [MultilinearMap.map_update_sub,ht t ht',sub_zero,update_eq_self] at e
      rw [e]
      apply sum_eq_zero
      intro i _
      by_cases hi : i ∈ Z
      · by_cases h : i = a j
        · rw [h,hz,mul_zero]
        rw [Pi.sub_apply,he' i hi h,sub_self,zero_mul]
      rw [ho i hi,mul_zero]
  exact aux univ A (by simp)

end AlgebraicLifting.GTheorem.McMullen
