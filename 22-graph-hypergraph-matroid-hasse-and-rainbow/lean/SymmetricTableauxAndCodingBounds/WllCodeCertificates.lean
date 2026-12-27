module

public import SymmetricTableauxAndCodingBounds.WllCodeBounds
public import SymmetricTableauxAndCodingBounds.CodDelsarte

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

theorem perfect_hamming_seven :
    ∃ D : Submodule (ZMod 2) (Fin 7 → ZMod 2), Module.finrank (ZMod 2) D = 4 ∧
      (words D).card = 16 ∧ Separated (words D) 3 ∧
      (∃ x ∈ D, hammingNorm x = 3) ∧ ∀ z, listSize (words D) z 1 = 1 := by
  obtain ⟨D,hD,hsep,hc,hv⟩ := hamming_seven
  refine ⟨D,hD,hc,hsep,?_,?_⟩
  · by_contra! hz
    have hs : Separated (words D) 4 := by
      apply linear_separated.mpr
      intro x hx hn
      have := linear_separated.mp hsep x hx hn
      have := hz x hx
      omega
    have hu := binary_plotkin hs (ZMod.card 2) (by simp) (by simp)
    simp [hc] at hu
  · intro z
    have h : ∑ y, listSize (words D) y 1 = ∑ _ : Fin 7 → ZMod 2, 1 := by
      rw [listSize_sum, sum_const, smul_eq_mul, mul_one, card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact hv
    exact (sum_eq_sum_iff_of_le (fun y _ => packing_local hsep (t := 1)
      (by decide) y)).mp h z (mem_univ z)

def binaryCertificate (k : ℕ) : ℚ :=
  if k = 0 then 3 else if k = 1 ∨ k = 4 then 1 else 0

lemma binaryCertificate_eval (x : ℕ) :
    expansion 4 2 binaryCertificate x =
      3 + (Kraw 4 2 1 x : ℚ) + Kraw 4 2 4 x := by
  norm_num [expansion, binaryCertificate, sum_range_succ]

lemma binaryCertificate_bound (x : ℕ) (lo : 3 ≤ x) (hi : x ≤ 4) :
    expansion 4 2 binaryCertificate x ≤ 0 := by
  rw [binaryCertificate_eval]
  suffices (3 : ℤ) + Kraw 4 2 1 x + Kraw 4 2 4 x ≤ 0 by exact_mod_cast this
  rw [kraw_choose, kraw_choose]
  interval_cases x <;> decide +kernel

theorem binary_four_lp (C : Finset (Fin 4 → ZMod 2)) (h : Separated C 3) :
    3 * C.card ≤ 8 := by
  have hb := delsarte h binaryCertificate
    (fun k _ => by unfold binaryCertificate; split_ifs <;> norm_num)
    (fun x _ hd hn => by
      rw [Fintype.card_fin, ZMod.card]
      exact binaryCertificate_bound x hd (by simpa using hn))
  rw [Fintype.card_fin, ZMod.card, binaryCertificate_eval, kraw_diagonal, kraw_diagonal] at hb
  norm_num [binaryCertificate, Nat.choose] at hb
  rw [Nat.mul_comm]
  exact_mod_cast hb

end SymmetricTableauxAndCodingBounds.Coding
