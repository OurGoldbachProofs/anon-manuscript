import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Network
open Module
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- The test functionals pair triangularly with the first d iterates.
No nonsingularity assumption is made on the ambient bilinear form. -/
theorem momentDimension [FiniteDimensional K V] (L : ι → Module.End K V)
    (l : ι → V →ₗ[K] K) (v : ι → V) (m : ι → ℕ) (d : ℕ)
    (hm : ∀ i, d ≤ m i + 1)
    (hz : ∀ i a, a < m i → l i ((L i ^ a) (v i)) = 0)
    (hn : ∀ i, l i ((L i ^ m i) (v i)) ≠ 0)
    (hc : ∀ i j, i ≠ j → ∀ a b : ℕ, l i ((L i ^ a) ((L j ^ b) (v j))) = 0) :
    Fintype.card ι * d ≤ finrank K V := by
  classical
  let w : ι × Fin d → V := fun z => (L z.1 ^ z.2.val) (v z.1)
  have hw : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro c eq z
    let i := z.1
    have aux (s : ℕ) (b₀ : Fin d) (hs : d - 1 - b₀.val = s) : c (i,b₀) = 0 := by
      induction s using Nat.strong_induction_on generalizing b₀ with
      | ind s ih =>
        let r := b₀.val
        have hr : r < d := b₀.isLt
        let test := (l i).comp (L i ^ (m i - r))
        have h := congrArg test eq
        rw [map_sum,map_zero,Finset.sum_eq_single_of_mem (i,b₀)
          (Finset.mem_univ _) ] at h
        · rw [map_smul,smul_eq_mul] at h
          apply (mul_eq_zero.mp h).resolve_right
          change l i ((L i ^ (m i - r)) ((L i ^ r) (v i))) ≠ 0
          rw [← mul_apply_eq_comp,← pow_add,Nat.sub_add_cancel (by have := hm i; omega)]
          exact hn i
        rintro ⟨j,b⟩ _ hne
        rw [map_smul,smul_eq_mul]
        change c (j,b) * l i ((L i ^ (m i - r)) ((L j ^ b.val) (v j))) = 0
        by_cases hij : i = j
        · subst j
          by_cases lt : r < b.val
          · rw [ih (d-1-b.val) (by dsimp [r] at lt; omega) b rfl,zero_mul]
          have hbr : b.val ≠ r := fun he => hne (Prod.ext rfl (Fin.ext he))
          rw [← mul_apply_eq_comp,← pow_add,hz i _ (by have := hm i; omega),mul_zero]
        rw [hc i j hij,mul_zero]
    exact aux _ z.2 rfl
  simpa using hw.fintype_card_le_finrank

theorem octicVanishing [FiniteDimensional K V] (dim : finrank K V = 8)
    (L : Fin 3 → Module.End K V) (l : Fin 3 → V →ₗ[K] K) (v : Fin 3 → V)
    (hz : ∀ i, ∀ a : ℕ, a < 3 → l i ((L i ^ a) (v i)) = 0)
    (hc : ∀ i j, i ≠ j → ∀ a b : ℕ, l i ((L i ^ a) ((L j ^ b) (v j))) = 0) :
    ∃ i, ∀ a : ℕ, l i ((L i ^ a) (v i)) = 0 := by
  classical
  by_contra! bad
  let m := fun i => Nat.find (bad i)
  have hn (i : Fin 3) : l i ((L i ^ m i) (v i)) ≠ 0 := Nat.find_spec (bad i)
  have hm (i : Fin 3) : 4 ≤ m i + 1 := by
    have : ¬ m i < 3 := fun h => hn i (hz i (m i) h)
    omega
  have h₀ (i : Fin 3) (a : ℕ) (ha : a < m i) : l i ((L i ^ a) (v i)) = 0 :=
    not_ne_iff.mp (Nat.find_min (bad i) ha)
  have h := momentDimension L l v m 4 hm h₀ hn hc
  rw [Fintype.card_fin,dim] at h
  contradiction

end Char2Symplectic.Network
