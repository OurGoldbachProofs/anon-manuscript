module

public import SymmetricTableauxAndCodingBounds.CodGolayMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Golay


open Matrix Coding Finset

lemma weight_sum (x y : Word) : hammingNorm (x+y) + 2*∑ i, (x i*y i).val =
    hammingNorm x + hammingNorm y := by
  rw [weight_val,weight_val,weight_val,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ =>
    (show ∀ a b : Bit, (a+b).val + 2*(a*b).val = a.val+b.val by decide +kernel) (x i) (y i)

lemma weight_sum_div {x y : Word} (hx : x ∈ code) (hy : y ∈ code)
    (h₁ : 4 ∣ hammingNorm x) (h₂ : 4 ∣ hammingNorm y) : 4 ∣ hammingNorm (x+y) := by
  have h : 2 ∣ ∑ i, (x i*y i).val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val]
    exact dot_code _ _ hx hy
  have := weight_sum x y
  omega

lemma weight_unit (i : Index) : hammingNorm (Pi.single i (1 : Bit) : Half) = 1 := by
  rw [hammingNorm,card_eq_one]
  exact ⟨i,by ext j; simp [Pi.single_apply]⟩

lemma weight_row (i : Index) :
    hammingNorm (encode (Pi.single i 1)) = if i = 0 then 12 else 8 := by
  rw [weight_encode,weight_unit,single_vecMul,one_smul,weight_val]
  change 1 + ∑ j, (brow i j).val = _
  rw [row_weights]
  split <;> decide

theorem doubly_even {x : Word} (h : x ∈ code) : 4 ∣ hammingNorm x := by
  obtain ⟨u,rfl⟩ := h
  have e : u = ∑ i, Pi.single i (u i) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  refine sum_induction _ (fun z => 4 ∣ hammingNorm (encode z)) ?_ ?_ ?_
  · intro a b ha hb
    rw [map_add]
    exact weight_sum_div ⟨_,rfl⟩ ⟨_,rfl⟩ ha hb
  · simp
  · intro i _
    rcases binary (u i) with h|h
    · simp [h]
    · rw [h,weight_row]; split <;> decide

lemma bit_from_support {u v : Half}
    (h : (univ.filter fun i => u i ≠ 0) = univ.filter fun i => v i ≠ 0) : u = v := by
  funext i
  have he : u i ≠ 0 ↔ v i ≠ 0 := by
    simpa using (show i ∈ (univ.filter fun i => u i ≠ 0) ↔
      i ∈ (univ.filter fun i => v i ≠ 0) by rw [h])
  rcases binary (u i) with h₁|h₁ <;> rcases binary (v i) with h₂|h₂ <;>
    simp_all

lemma bound_small {u : Half} (h₁ : 0 < hammingNorm u) (h₂ : hammingNorm u ≤ 2) :
    8 ≤ hammingNorm u + hammingNorm (u ᵥ* B) := by
  rcases show hammingNorm u = 1 ∨ hammingNorm u = 2 by omega with he|he
  · obtain ⟨i,hi⟩ := card_eq_one.mp he
    have hu : u = Pi.single i 1 := by
      apply bit_from_support
      rw [hi]
      ext j
      simp [Pi.single_apply]
    rw [← weight_encode,hu,weight_row]
    split <;> decide
  · obtain ⟨i,j,hij,h⟩ := card_eq_two.mp he
    have hu : u = Pi.single i 1 + Pi.single j 1 := by
      apply bit_from_support
      rw [h]
      ext k
      by_cases hki : k = i
      · simp [hki,Pi.single_apply,hij]
      · simp [hki,Pi.single_apply]
    rw [he,hu,add_vecMul,single_vecMul,single_vecMul,one_smul,one_smul,weight_val]
    exact Nat.add_le_add_left (pair_weights i j hij) 2

theorem min_weight {x : Word} (hx : x ∈ code) (hne : x ≠ 0) : 8 ≤ hammingNorm x := by
  have hd := doubly_even hx
  have hp := hammingNorm_pos_iff.mpr hne
  obtain ⟨u,rfl⟩ := hx
  have hn : u ≠ 0 := fun e => hne (by rw [e, map_zero])
  have hn' : u ᵥ* B ≠ 0 := fun e => hn (by rw [← swap u, e, zero_vecMul])
  have ha := hammingNorm_pos_iff.mpr hn
  have hb := hammingNorm_pos_iff.mpr hn'
  rw [weight_encode] at hd hp ⊢
  by_cases h : hammingNorm u ≤ 2
  · exact bound_small ha h
  by_cases h' : hammingNorm (u ᵥ* B) ≤ 2
  · simpa only [swap,add_comm (hammingNorm (u ᵥ* B))] using bound_small hb h'
  omega

theorem min_distance :
    (∀ x ∈ code, ∀ y ∈ code, x ≠ y → 8 ≤ hammingDist x y) ∧
      ∃ x ∈ code, ∃ y ∈ code, hammingDist x y = 8 := by
  constructor
  · intro x hx y hy hne
    rw [hammingDist_eq_hammingNorm]
    apply min_weight (code.add_mem (code.neg_mem hx) hy)
    simpa [neg_add_eq_zero] using hne
  · refine ⟨encode (Pi.single 1 1),⟨_,rfl⟩,0,code.zero_mem,?_⟩
    rw [hammingDist_zero_right,weight_row,ite_eq_right (by decide)]

end SymmetricTableauxAndCodingBounds.Golay
