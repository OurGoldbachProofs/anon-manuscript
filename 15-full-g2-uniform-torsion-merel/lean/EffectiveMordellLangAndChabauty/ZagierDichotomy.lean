module

public import EffectiveMordellLangAndChabauty.ZagierPlaces
public import EffectiveMordellLangAndChabauty.ZagierRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open Real
open scoped goldenRatio

variable {K : Type*} [Field K] [NumberField K]

theorem weilLog_torsion {x : K} (hx : IsOfFinOrder x) : weilLog x = 0 := by
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  have ht := weilLog_pow x n
  rw [he, show weilLog (1 : K) = 0 by simp [weilLog]] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

theorem diagonalExceptional {x y : K} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : x ^ n + y ^ m = 1) (he : x ^ n * y ^ m = 1) :
    IsOfFinOrder x ∧ IsOfFinOrder y := by
  obtain ⟨hx, hy⟩ := sixthExceptional.mp ⟨h, he⟩
  refine ⟨ofTorsionPower hn (hx.isOfFinOrder (by decide)), ofTorsionPower hm ?_⟩
  rw [hy]
  exact hx.inv.isOfFinOrder (by decide)

/-- The two alternatives are disjoint. The first consists of at most twice the
product of the exponents, even after arbitrary extensions of the number field. -/
theorem diagonalHeightDichotomy {x y : K} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ n + y ^ m = 1) :
    (IsOfFinOrder x ∧ IsOfFinOrder y ∧ weilLog x + weilLog y = 0) ∨
      (0 < log φ / 2 / (max n m : ℕ) ∧
        log φ / 2 / (max n m : ℕ) ≤ weilLog x + weilLog y) := by
  rcases eq_or_ne (x ^ n * y ^ m) 1 with he | he
  · obtain ⟨hu, hv⟩ := diagonalExceptional hn hm h he
    exact Or.inl ⟨hu, hv, by rw [weilLog_torsion hu, weilLog_torsion hv, add_zero]⟩
  · exact Or.inr (zagier_diagonal hn hm hx hy h he)

omit [NumberField K] in
theorem triangleEmbedding_torsion_iff (σ : K →+* ℂ) (x : K) :
    IsOfFinOrder (σ x) ↔ IsOfFinOrder x := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← map_pow, map_eq_one_iff σ σ.injective]

/-- Uniform control of the exceptional set in an arbitrary number field. -/
theorem diagonalGap_offFinite (σ : K →+* ℂ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ 6)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (diagonalSolutions ζ n m).card = 2*n*m ∧
      ∀ x y : K, x ≠ 0 → y ≠ 0 → x ^ n + y ^ m = 1 →
        ((σ x, σ y) ∈ diagonalSolutions ζ n m ↔ weilLog x + weilLog y = 0) ∧
        ((σ x, σ y) ∉ diagonalSolutions ζ n m →
          log φ / 2 / (max n m : ℕ) ≤ weilLog x + weilLog y) := by
  refine ⟨diagonalSolutions_card hz hn hm, ?_⟩
  intro x y hx hy h
  rw [diagonalSolutions_iff hz hn hm, triangleEmbedding_torsion_iff,
    triangleEmbedding_torsion_iff, ← map_pow, ← map_pow, ← map_add, h, map_one]
  rcases diagonalHeightDichotomy hn hm hx hy h with ⟨hu, hv, ht⟩ | ⟨hp, ht⟩
  · simp [hu, hv, ht]
  · have hne := (hp.trans_le ht).ne'
    exact ⟨⟨fun hu ↦ by rw [weilLog_torsion hu.1, weilLog_torsion hu.2.1, add_zero],
      fun hz' ↦ (hne hz').elim⟩, fun _ ↦ ht⟩

#print axioms weilLog_torsion
#print axioms diagonalExceptional
#print axioms diagonalHeightDichotomy
#print axioms triangleEmbedding_torsion_iff
#print axioms diagonalGap_offFinite

end EffectiveMordellLangAndChabauty
