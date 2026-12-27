module

public import SymmetricTableauxAndCodingBounds.CodLinearDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

variable {ι K R : Type*} [Fintype ι] [Field K]
  [CommRing R]

lemma twoWeights {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (X Y : R) :
    (∏ i, if p i then Y else X) =
      X ^ (Fintype.card α - (univ.filter p).card) * Y ^ (univ.filter p).card := by
  have e := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at e
  rw [prod_ite, prod_const, prod_const, mul_comm]
  congr 2
  omega

lemma wordProduct [DecidableEq K] (x : ι → K) (X Y : R) :
    (∏ i, if x i = 0 then X else Y) =
      X ^ (Fintype.card ι - hammingNorm x) * Y ^ hammingNorm x := by
  simpa only [ite_not, hammingNorm] using twoWeights (fun i => x i ≠ 0) X Y

lemma map_enumerator [Fintype K] [DecidableEq K] {S : Type*} [CommRing S] (f : R →+* S)
    (C : Submodule K (ι → K)) (X Y : R) :
    f (enumerator C X Y) = enumerator C (f X) (f Y) := by
  simp only [enumerator, map_sum, map_pow, map_mul]

lemma char_dot (ψ : AddChar K R) (x y : ι → K) :
    ψ (dotProduct x y) = ∏ i, ψ (x i * y i) := by
  classical
  unfold dotProduct
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, ψ.map_add_eq_mul, ih]

variable [Fintype K] [DecidableEq K]

section Fourier
variable [IsDomain R] {ψ : AddChar K R}

lemma char_letter (hψ : ψ.IsPrimitive) (b : K) (X Y : R) :
    (∑ a, ψ (a * b) * (if a = 0 then X else Y)) =
    if b = 0 then X + ((Fintype.card K : R) - 1) * Y else X - Y := by
  have h (a : K) : ψ (a * b) * (if a = 0 then X else Y) =
      (if a = 0 then X - Y else 0) + ψ (a * b) * Y := by
    by_cases ha : a = 0 <;> simp [ha]
  simp_rw [h]
  rw [sum_add_distrib, Fintype.sum_ite_eq', ← sum_mul, AddChar.sum_mulShift b hψ]
  split <;> push_cast <;> ring

lemma char_weight [DecidableEq ι] (hψ : ψ.IsPrimitive) (x : ι → K) (X Y : R) :
    (∑ y : ι → K, ψ (dotProduct y x) *
      (X ^ (Fintype.card ι - hammingNorm y) * Y ^ hammingNorm y)) =
    (X + ((Fintype.card K : R) - 1) * Y) ^ (Fintype.card ι - hammingNorm x) *
      (X - Y) ^ hammingNorm x := by
  simp_rw [char_dot, ← wordProduct, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => ψ (a * x i) * if a = 0 then X else Y)]
  simp_rw [char_letter hψ]

lemma char_subspace (hψ : ψ.IsPrimitive) (C : Submodule K (ι → K)) (y : ι → K) :
    (∑ x ∈ words C, ψ (dotProduct y x)) =
      if y ∈ words (dual C) then ((words C).card : R) else 0 := by
  split
  next hy =>
    have h := mem_dual.mp (mem_words.mp hy)
    rw [sum_congr rfl (g := fun _ => (1 : R)) (fun x hx => by
      rw [dotProduct_comm y x, h x (mem_words.mp hx), ψ.map_zero_eq_one])]
    simp
  next hy =>
    rw [mem_words, mem_dual] at hy
    push Not at hy
    obtain ⟨x, hx, h⟩ := hy
    obtain ⟨b, hb⟩ := AddChar.ne_one_iff.mp (hψ h)
    rw [AddChar.mulShift_apply] at hb
    refine (mul_eq_zero.mp (show (ψ (dotProduct x y * b) - 1) *
        (∑ z ∈ words C, ψ (dotProduct y z)) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hb)
    rw [sub_mul, one_mul, sub_eq_zero, mul_sum]
    refine sum_nbij' (fun z => b • x + z) (fun z => z - b • x) ?_ ?_
      (fun _ _ => by abel) (fun _ _ => by abel) ?_
    · exact fun z hz => mem_words.mpr (C.add_mem (C.smul_mem b hx) (mem_words.mp hz))
    · exact fun z hz => mem_words.mpr (C.sub_mem (mem_words.mp hz) (C.smul_mem b hx))
    · intro z _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm y x,
        mul_comm b, ψ.map_add_eq_mul]

theorem macWilliams_character [DecidableEq ι] (hψ : ψ.IsPrimitive) (C : Submodule K (ι → K)) (X Y : R) :
    ((words C).card : R) * enumerator (dual C) X Y =
      enumerator C (X + ((Fintype.card K : R) - 1) * Y) (X - Y) := by
  unfold enumerator
  simp_rw [← char_weight hψ _ X Y]
  rw [sum_comm]
  simp_rw [← sum_mul, char_subspace hψ, ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]

end Fourier

variable [DecidableEq ι]

open MvPolynomial in
theorem macWilliams_integral (C : Submodule K (ι → K)) :
    ((words C).card : MvPolynomial (Fin 2) ℤ) * enumerator (dual C) (X 0) (X 1) =
      enumerator C (X 0 + ((Fintype.card K : MvPolynomial (Fin 2) ℤ) - 1) * X 1)
        (X 0 - X 1) := by
  let χ := AddChar.FiniteField.primitiveChar K ℚ
    (by rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite K).symm)
  let L := CyclotomicField χ.n ℚ
  let f := (MvPolynomial.C : L →+* MvPolynomial (Fin 2) L).toMonoidHom
  have h := χ.prim.compMulHom_of_isPrimitive (f := f)
    (MvPolynomial.C_injective (Fin 2) L)
  apply MvPolynomial.map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
  simp only [map_mul, map_natCast, map_enumerator, map_X, map_add, map_sub, map_one]
  exact macWilliams_character h C (X 0) (X 1)

theorem macWilliams (C : Submodule K (ι → K)) (X Y : R) :
    ((words C).card : R) * enumerator (dual C) X Y =
      enumerator C (X + ((Fintype.card K : R) - 1) * Y) (X - Y) := by
  have h := congrArg (MvPolynomial.eval ![X, Y]) (congrArg
    (MvPolynomial.map (Int.castRingHom R)) (macWilliams_integral C))
  simpa only [map_mul, map_natCast, map_enumerator, MvPolynomial.map_X, map_add, map_sub,
    map_one, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end SymmetricTableauxAndCodingBounds.Coding
