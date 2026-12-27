module

public import SymmetricTableauxAndCodingBounds.CodGolayDistance
public import SymmetricTableauxAndCodingBounds.CodMacWilliams

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Golay


open Matrix Coding Finset

lemma ones_mem : (1 : Word) ∈ code := by
  rw [← self_dual]
  intro x hx
  have he : ((hammingNorm x : ℕ) : Bit) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 2).mpr (dvd_trans (by decide : 2 ∣ 4) (doubly_even hx))
  rw [weight_val, Nat.cast_sum] at he
  simpa [dotProduct, ZMod.natCast_zmod_val] using he

lemma complement (x : Word) : hammingNorm x + hammingNorm (x+1) = 24 := by
  rw [weight_val,weight_val,← Finset.sum_add_distrib]
  refine (sum_const_nat (m:=1) ?_).trans ?_
  · intro i _
    exact (show ∀ a : Bit, a.val + (a+1).val = 1 by decide +kernel) (x i)
  · simp

lemma full_weight (x : Word) : hammingNorm x = 24 ↔ x = 1 := by
  have he := complement x
  have hm : x + 1 = 0 ↔ x = 1 := by rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  rw [← hm,← hammingNorm_eq_zero]
  omega

lemma spectrum {x : Word} (hx : x ∈ code) :
    hammingNorm x ∈ ({0,8,12,16,24} : Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  by_cases he : x = 0
  · exact .inl (hammingNorm_eq_zero.mpr he)
  by_cases he' : x = 1
  · exact .inr (.inr (.inr (.inr ((full_weight _).mpr he'))))
  have h₁ := min_weight hx he
  have h₂ := min_weight (code.add_mem hx ones_mem) (by rwa [Ne,add_eq_zero_iff_eq_neg,
    CharTwo.neg_eq])
  have h₃ := complement x
  have h₄ := doubly_even hx
  omega

noncomputable def A (k : ℕ) := #((words code).filter fun x => hammingNorm x = k)

lemma a_zero : A 0 = 1 := by
  unfold A
  rw [card_eq_one]
  refine ⟨0,?_⟩
  ext x
  simp
  exact fun e => e.symm ▸ code.zero_mem

lemma a_full : A 24 = 1 := by
  unfold A
  rw [card_eq_one]
  refine ⟨1,?_⟩
  ext x
  simp [full_weight]
  exact fun e => e.symm ▸ ones_mem

lemma enumerator_form {R : Type} [CommRing R] (X Y : R) :
    enumerator code X Y =
      X^24 + A 8 * (X^16 * Y^8) + A 12 * (X^12 * Y^12) + A 16 * (X^8 * Y^16) + Y^24 := by
  unfold enumerator
  rw [length_24,← sum_fiberwise_of_maps_to (fun x hx => spectrum (mem_words.mp hx))]
  have level (k : ℕ) :
      ∑ x ∈ words code with hammingNorm x = k, X^(24-hammingNorm x) * Y^hammingNorm x =
        A k * (X^(24-k) * Y^k) := by
    rw [← nsmul_eq_mul]
    exact (sum_congr rfl fun x h => by rw [(mem_filter.mp h).2]).trans (sum_const _)
  simp only [level]
  norm_num [a_zero,a_full]
  ring

lemma moment (X : ℤ) :
    4096 * (X^24 + A 8 * X^16 + A 12 * X^12 + A 16 * X^8 + 1) =
      (X+1)^24 + A 8 * ((X+1)^16 * (X-1)^8) + A 12 * ((X+1)^12 * (X-1)^12) +
        A 16 * ((X+1)^8 * (X-1)^16) + (X-1)^24 := by
  have h := macWilliams code X 1
  rw [self_dual,cardinality,enumerator_form,enumerator_form] at h
  norm_num [Bit,ZMod.card] at h
  exact h

theorem weight_counts : A 8 = 759 ∧ A 12 = 2576 ∧ A 16 = 759 := by
  have h₁ := moment 1
  have h₂ := moment 2
  have h₄ := moment 4
  norm_num at h₁ h₂ h₄
  refine ⟨?_,?_,?_⟩ <;> zify <;> linarith only [h₁,h₂,h₄]

theorem weight_enumerator {R : Type} [CommRing R] (X Y : R) :
    enumerator code X Y = X^24 + 759*X^16*Y^8 + 2576*X^12*Y^12 + 759*X^8*Y^16 + Y^24 := by
  obtain ⟨h₁,h₂,h₃⟩ := weight_counts
  rw [enumerator_form,h₁,h₂,h₃]
  push_cast
  ring

end SymmetricTableauxAndCodingBounds.Golay
