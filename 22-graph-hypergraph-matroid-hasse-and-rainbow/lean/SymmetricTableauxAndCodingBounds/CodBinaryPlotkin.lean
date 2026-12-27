module

public import SymmetricTableauxAndCodingBounds.CodPlotkin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
  {C : Finset (ι → α)} {d : ℕ}

lemma binary_odd_energy (hq : Fintype.card α = 2) (hc : C.card % 2 = 1) :
    2 * (Fintype.card ι : ℤ) ≤ dotProduct (centerSum C) (centerSum C) := by
  have h (j : ι × α) : (1 : ℤ) ≤ centerSum C j * centerSum C j := by
    have hv : centerSum C j = 2 * ((C.filter fun x => x j.1 = j.2).card : ℤ) - C.card := by
      unfold centerSum feature contrast
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hq]
      have e (x : ι → α) : (if x j.1 = j.2 then ((2 : ℕ) : ℤ) else 0) =
          (2 : ℤ) * (if x j.1 = j.2 then 1 else 0) := by split <;> norm_num
      simp_rw [e, ← mul_sum, sum_boole]
    have hne : centerSum C j ≠ 0 := by omega
    have hs := sq_pos_of_ne_zero hne
    rw [sq] at hs
    omega
  have hl := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_prod, hq,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm] at hl
  exact hl

lemma binary_rounded_size (sep : Separated C d) (hq : Fintype.card α = 2)
    (hd : d ≤ Fintype.card ι) (hn : Fintype.card ι < 2 * d) :
    (C.card + C.card % 2) * (2 * d - Fintype.card ι) ≤ 2 * d := by
  rcases Nat.mod_two_eq_zero_or_one C.card with h | h
  · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    simpa [hq, h] using plotkin sep
  rw [h]
  by_cases he : C.card ≤ 1
  · exact (Nat.mul_le_mul (show C.card + 1 ≤ 2 by omega) (show 2 * d - Fintype.card ι ≤ d
      by omega))
  have hm : 0 < (C.card : ℤ) - 1 := by omega
  have hl := (binary_odd_energy hq h).trans (centerSum_upper sep)
  rw [hq] at hl
  apply (Nat.cast_le (α := ℤ)).mp
  rw [Nat.cast_mul, Nat.cast_sub hn.le]
  push_cast at hl ⊢
  apply le_of_mul_le_mul_left _ hm
  linarith only [hl]

/-- Binary sharpened bound, including the even-distance case. -/
theorem binary_plotkin (sep : Separated C d) (hq : Fintype.card α = 2)
    (hd : d ≤ Fintype.card ι) (hn : Fintype.card ι < 2 * d) :
    C.card ≤ 2 * (d / (2 * d - Fintype.card ι)) := by
  have h := binary_rounded_size sep hq hd hn
  have eq : C.card + C.card % 2 = 2 * ((C.card + 1) / 2) := by omega
  rw [eq, Nat.mul_assoc] at h
  have hh := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn)).mpr
    (Nat.le_of_mul_le_mul_left h (by decide))
  omega

lemma fixed_symbol_plotkin (sep : Separated C d) (hq : Fintype.card α = 2)
    (hn : Fintype.card ι = 2 * d) (i : ι) (a : α) (ha : ∀ x ∈ C, x i = a) :
    C.card ≤ 2 * d := by
  rcases C.eq_empty_or_nonempty with rfl | hc
  · simp
  have g (b : α) : centerSum C (i, b) * centerSum C (i, b) = (C.card : ℤ) ^ 2 := by
    have h : centerSum C (i, b) = (C.card : ℤ) * contrast a b := by
      unfold centerSum
      rw [← nsmul_eq_mul]
      exact sum_eq_card_nsmul fun x hx => by simp [feature, ha x hx]
    rw [h]
    unfold contrast
    rw [hq]
    split <;> push_cast <;> ring
  have lo : (2 : ℤ) * (C.card : ℤ) ^ 2 ≤ dotProduct (centerSum C) (centerSum C) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (single_le_sum
      (fun _ _ => sum_nonneg (fun _ _ => mul_self_nonneg _)) (mem_univ i))
    simp only [g, sum_const, nsmul_eq_mul, card_univ, hq, Nat.cast_ofNat, le_refl]
  have hl := lo.trans (centerSum_upper sep)
  rw [hq, hn] at hl
  apply (Nat.cast_le (α := ℤ)).mp
  push_cast at hl ⊢
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hc) : (0 : ℤ) < C.card)
  linarith only [hl]

theorem binary_plotkin_boundary (sep : Separated C d) (hq : Fintype.card α = 2)
    (hd : 0 < d) (hn : Fintype.card ι = 2 * d) : C.card ≤ 4 * d := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have h (a : α) (_ : a ∈ univ) : (C.filter fun x => x i = a).card ≤ 2 * d :=
    fixed_symbol_plotkin (sep.subset (filter_subset _ _)) hq hn i a
      (fun _ hx => (mem_filter.mp hx).2)
  have hx := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter, sum_const, card_univ, hq] at hx
  simp [smul_eq_mul] at hx
  omega

section Parity
variable {β : Type*}

def ones (x : ι → Bool) : ℕ := (univ.filter fun i => x i = true).card

def parityExtend (e : β ≃ Bool) (x : ι → β) : Option ι → Bool
  | none => decide (ones (e ∘ x) % 2 = 1)
  | some i => e (x i)

lemma parityExtend_injective (e : β ≃ Bool) :
    Function.Injective (parityExtend (ι := ι) e) := by
  intro x y h
  funext i
  exact e.injective (congrFun h (some i))

lemma distanceSum [DecidableEq β] (x y : ι → β) :
    hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  rw [sum_boole, Nat.cast_id]; rfl

lemma hammingWeight_pair (x y : ι → Bool) :
    hammingDist x y + 2 * (univ.filter fun i => x i = true ∧ y i = true).card =
      ones x + ones y := by
  have h (p : ι → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp
  unfold ones
  rw [distanceSum, h, h, h, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> decide

lemma parity_distance [DecidableEq β] (e : β ≃ Bool) (x y : ι → β) :
    hammingDist (parityExtend e x) (parityExtend e y) =
      hammingDist x y % 2 + hammingDist x y := by
  have eq : hammingDist (e ∘ x) (e ∘ y) = hammingDist x y :=
    hammingDist_comp (x := x) (y := y) (fun _ => e) (fun _ => e.injective)
  have hp := hammingWeight_pair (e ∘ x) (e ∘ y)
  rw [eq] at hp
  rw [distanceSum, Fintype.sum_option]
  change (if decide (ones (e ∘ x) % 2 = 1) ≠ decide (ones (e ∘ y) % 2 = 1) then 1 else 0) +
    (∑ i, if (e ∘ x) i ≠ (e ∘ y) i then 1 else 0) = _
  rw [← distanceSum, eq]
  congr 1
  split <;> simp_all only [ne_eq, decide_eq_decide] <;> omega

end Parity

theorem parity_extension (sep : Separated C d) (hq : Fintype.card α = 2) (hd : Odd d) :
    ∃ D : Finset (Option ι → Bool), D.card = C.card ∧ Separated D (d + 1) := by
  classical
  let e := Fintype.equivOfCardEq (show Fintype.card α = Fintype.card Bool by simp [hq])
  refine ⟨C.image (parityExtend e), card_image_of_injective _ (parityExtend_injective e), ?_⟩
  intro a ha b hb ne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have he := sep x hx y hy (fun h => ne (congrArg _ h))
  rw [parity_distance]
  obtain ⟨k,hk⟩ := hd
  omega

theorem binary_plotkin_odd (sep : Separated C d) (hq : Fintype.card α = 2)
    (hd : Odd d) (hdn : d ≤ Fintype.card ι) (hn : Fintype.card ι ≤ 2 * d) :
    C.card ≤ 2 * ((d + 1) / (2 * d + 1 - Fintype.card ι)) := by
  obtain ⟨D, he, hs⟩ := parity_extension sep hq hd
  have h := binary_plotkin hs Fintype.card_bool (by rw [Fintype.card_option]; omega)
    (by rw [Fintype.card_option]; omega)
  rw [he, Fintype.card_option, show 2 * (d + 1) - (Fintype.card ι + 1) =
    2 * d + 1 - Fintype.card ι by omega] at h
  exact h

theorem binary_plotkin_odd_boundary (sep : Separated C d) (hq : Fintype.card α = 2)
    (hd : Odd d) (hn : Fintype.card ι = 2 * d + 1) : C.card ≤ 4 * (d + 1) := by
  obtain ⟨D, he, hs⟩ := parity_extension sep hq hd
  rw [← he]
  exact binary_plotkin_boundary hs Fintype.card_bool (Nat.succ_pos _)
    (by rw [Fintype.card_option]; omega)

end SymmetricTableauxAndCodingBounds.Coding
