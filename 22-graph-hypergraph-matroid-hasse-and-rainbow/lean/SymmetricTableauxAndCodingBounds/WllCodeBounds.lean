module

public import SymmetricTableauxAndCodingBounds.CodBinaryPlotkin
public import SymmetricTableauxAndCodingBounds.CodLinearGV

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

/-- Binary length four, arbitrary subsets including nonlinear codes. -/
theorem binary_four (C : Finset (Fin 4 → ZMod 2)) (h : Separated C 3) : C.card ≤ 2 := by
  have b := binary_plotkin_odd h (ZMod.card 2) (by decide)
    (by simp) (by simp)
  simpa using b

theorem binary_four_impossible (C : Finset (Fin 4 → ZMod 2)) (hc : C.card = 4) :
    ¬ Separated C 3 := by
  intro h
  have := binary_four C h
  omega

def ternaryEncode : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3) where
  toFun x := ![x 0, x 1, x 0 + x 1, x 0 - x 1]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> abel
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [mul_add, mul_sub]

lemma ternary_injective : Function.Injective ternaryEncode := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

lemma ternary_weight : ∀ a b : ZMod 3, a ≠ 0 ∨ b ≠ 0 →
    hammingNorm ![a, b, a + b, a - b] = 3 := by decide +kernel

def ternaryMDS := ternaryEncode.range

theorem ternary_mds :
    Module.finrank (ZMod 3) ternaryMDS = 2 ∧
    (words ternaryMDS).card = 9 ∧ Separated (words ternaryMDS) 3 ∧
    (words ternaryMDS).card = Fintype.card (ZMod 3) ^ (4 - 3 + 1) := by
  have hc : (words ternaryMDS).card = 9 := by
    have h : words ternaryMDS = univ.image ternaryEncode := by
      ext x
      simp [ternaryMDS, LinearMap.mem_range]
    rw [h, card_image_of_injective _ ternary_injective, card_univ]
    simp [ZMod.card]
  refine ⟨?_, hc, linear_separated.mpr ?_, by rw [hc, ZMod.card]; decide⟩
  · unfold ternaryMDS
    rw [← (LinearEquiv.ofInjective ternaryEncode ternary_injective).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  · rintro _ ⟨x,rfl⟩ ne
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! he
      exact ne (by rw [show x = 0 from funext (fun i => by fin_cases i <;> simp [he]), map_zero])
    exact (ternary_weight _ _ h).ge

def simplexEncode : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x := ![x 0, x 1, x 0 + x 1]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
    abel
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [mul_add]

lemma simplex_injective : Function.Injective simplexEncode := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

lemma simplex_weight : ∀ a b : ZMod 2, a ≠ 0 ∨ b ≠ 0 →
    hammingNorm ![a, b, a + b] = 2 := by decide +kernel

def simplex := simplexEncode.range

theorem simplex_tight :
    (words simplex).card = 4 ∧ Separated (words simplex) 2 ∧
      (words simplex).card * (2 * 2 - (2 - 1) * 3) = 2 * 2 := by
  have hc : (words simplex).card = 4 := by
    have h : words simplex = univ.image simplexEncode := by
      ext x
      simp [simplex, LinearMap.mem_range]
    rw [h, card_image_of_injective _ simplex_injective, card_univ]
    simp [ZMod.card]
  refine ⟨hc, linear_separated.mpr ?_, by rw [hc]⟩
  rintro _ ⟨x,rfl⟩ ne
  have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! he
    exact ne (by rw [show x = 0 from funext (fun i => by fin_cases i <;> simp [he]), map_zero])
  exact (simplex_weight _ _ h).ge

theorem plotkin_boundary_example :
    ∃ C : Finset (Option (Fin 3) → Bool), Separated C 2 ∧ C.card = 8 ∧
      2 * 2 = (2 - 1) * Fintype.card (Option (Fin 3)) ∧ 2 * 2 < C.card := by
  obtain ⟨D,hD,hs⟩ := parity_extension
    (separated_one (univ : Finset (Fin 3 → Bool))) Fintype.card_bool (by decide)
  exact ⟨D, hs, by simp [hD], by simp, by simp [hD]⟩

theorem hamming_seven :
    ∃ D : Submodule (ZMod 2) (Fin 7 → ZMod 2), Module.finrank (ZMod 2) D = 4 ∧
      Separated (words D) 3 ∧ (words D).card = 16 ∧
        (words D).card * volume 7 2 1 = 2 ^ 7 := by
  classical
  obtain ⟨D,hD,hs⟩ := linear_varshamov (ZMod 2) 7 4 3 (by decide)
    (by rw [ZMod.card]; decide +kernel)
  have hc : (words D).card = 16 := by
    rw [card_words, Module.card_eq_pow_finrank (K := ZMod 2), hD, ZMod.card]
    decide
  exact ⟨D,hD,hs,hc,by rw [hc]; decide +kernel⟩

end SymmetricTableauxAndCodingBounds.Coding
