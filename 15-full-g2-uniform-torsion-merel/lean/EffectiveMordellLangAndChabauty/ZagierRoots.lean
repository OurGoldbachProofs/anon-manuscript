module

public import EffectiveMordellLangAndChabauty.ZagierTriangle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open Polynomial

/-- Algebraic form of the two exceptional points. -/
theorem sixthExceptional {K : Type*} [Field K] [CharZero K] {x y : K} :
    x + y = 1 ∧ x*y = 1 ↔ IsPrimitiveRoot x 6 ∧ y = x⁻¹ := by
  have hc : IsPrimitiveRoot x 6 ↔ x ^ 2 - x + 1 = 0 := by
    rw [← isRoot_cyclotomic_iff, cyclotomic_six]
    simp [Polynomial.IsRoot]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨hc.mpr (by linear_combination x * h - hp), eq_inv_of_mul_eq_one_right hp⟩
  · rintro ⟨hx, rfl⟩
    have hn := hx.ne_zero (by decide)
    refine ⟨?_, mul_inv_cancel₀ hn⟩
    apply mul_left_cancel₀ hn
    rw [mul_add, mul_inv_cancel₀ hn]
    linear_combination hc.mp hx

theorem triangleTorsion_iff {x y : ℂ} :
    IsOfFinOrder x ∧ IsOfFinOrder y ∧ x + y = 1 ↔ IsPrimitiveRoot x 6 ∧ y = x⁻¹ := by
  constructor
  · rintro ⟨hx, hy, h⟩
    obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
    obtain ⟨m, hm, hf⟩ := hy.exists_pow_eq_one
    have hz := unitTriangle_identity x y h
    rw [Complex.norm_eq_one_of_pow_eq_one he hn.ne',
      Complex.norm_eq_one_of_pow_eq_one hf hm.ne'] at hz
    have h0 : ‖1 - x*y‖ = 0 := by nlinarith only [hz]
    exact sixthExceptional.mp ⟨h, (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨hx.isOfFinOrder (by decide), hx.inv.isOfFinOrder (by decide),
      (sixthExceptional.mpr ⟨hx, rfl⟩).1⟩

/-- The result is independent of the orientation of the primitive sixth root. -/
theorem triangleTorsion_two {x y ζ : ℂ} (hz : IsPrimitiveRoot ζ 6) :
    IsOfFinOrder x ∧ IsOfFinOrder y ∧ x + y = 1 ↔
      (x = ζ ∧ y = ζ⁻¹) ∨ (x = ζ⁻¹ ∧ y = ζ) := by
  rw [triangleTorsion_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hx.pow_eq_one
    have hc := (hz.pow_iff_coprime (by decide) i).mp hx
    have hi' : i = 1 ∨ i = 5 := by
      revert hc
      interval_cases i <;> decide
    rcases hi' with rfl | rfl
    · exact Or.inl (by simp)
    · have ht : ζ ^ 5 = ζ⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ]; exact hz.pow_eq_one)
      exact Or.inr (by simp [ht])
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hz, rfl⟩
    · exact ⟨hz.inv, (inv_inv _).symm⟩

theorem triangleOrder_eighteen {x : ℂ} :
    IsPrimitiveRoot (x ^ 3) 6 ↔ IsPrimitiveRoot x 18 := by
  constructor
  · intro hx
    have hd : 3 ∣ orderOf x :=
      dvd_trans (show 3 ∣ 6 by decide) (hx.eq_orderOf.symm ▸ orderOf_pow_dvd (x := x) 3)
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_pow_of_dvd (by decide) hd] at hx
    rw [IsPrimitiveRoot.iff_orderOf, ← Nat.div_mul_cancel hd, hx]
  · exact fun hx ↦ hx.pow (by decide) (by decide)

theorem ofTorsionPower {K : Type*} [Monoid K] {x : K} {n : ℕ}
    (hn : 0 < n) (hx : IsOfFinOrder (x ^ n)) : IsOfFinOrder x := by
  obtain ⟨r, hr, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n*r, Nat.mul_pos hn hr, (pow_mul x n r).trans he⟩

/-- Exact classification on the cubic, with one point per primitive eighteenth root. -/
theorem cubicTorsion_iff {x y : ℂ} :
    IsOfFinOrder x ∧ IsOfFinOrder y ∧ x ^ 3 + y = 1 ↔
      IsPrimitiveRoot x 18 ∧ y = (x ^ 3)⁻¹ := by
  rw [← triangleOrder_eighteen, ← triangleTorsion_iff]
  exact ⟨fun h ↦ ⟨h.1.pow, h.2⟩, fun h ↦ ⟨ofTorsionPower (by decide) h.1, h.2⟩⟩

/-- Two disjoint products of root sets. -/
noncomputable def diagonalSolutions (ζ : ℂ) (n m : ℕ) : Finset (ℂ × ℂ) :=
  (nthRootsFinset n ζ ×ˢ nthRootsFinset m ζ⁻¹) ∪
  (nthRootsFinset n ζ⁻¹ ×ˢ nthRootsFinset m ζ)

theorem diagonalSolutions_iff {ζ : ℂ} (hz : IsPrimitiveRoot ζ 6)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {x y : ℂ} :
    (x, y) ∈ diagonalSolutions ζ n m ↔
      IsOfFinOrder x ∧ IsOfFinOrder y ∧ x ^ n + y ^ m = 1 := by
  simp only [diagonalSolutions, Finset.mem_union, Finset.mem_product,
    mem_nthRootsFinset hn, mem_nthRootsFinset hm, ← triangleTorsion_two hz]
  exact ⟨fun h ↦ ⟨ofTorsionPower hn h.1, ofTorsionPower hm h.2.1, h.2.2⟩,
    fun h ↦ ⟨h.1.pow, h.2.1.pow, h.2.2⟩⟩

theorem triangleFiber_card {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) :
    (nthRootsFinset n z).card = n := by
  classical
  have ht := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [nthRootsFinset_def, Multiset.toFinset_card_of_nodup (ht.nthRoots_nodup hz),
    ht.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq z hn)]

theorem diagonalSolutions_card {ζ : ℂ} (hz : IsPrimitiveRoot ζ 6)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (diagonalSolutions ζ n m).card = 2*n*m := by
  have hp := hz.ne_zero (by decide)
  have hzi : ζ ≠ ζ⁻¹ := by
    intro he
    have h2 : ζ ^ 2 = 1 := by rw [sq, ← inv_mul_cancel₀ hp, ← he]
    exact (by decide : ¬ 6 ∣ 2) ((hz.pow_eq_one_iff_dvd 2).mp h2)
  unfold diagonalSolutions
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
    triangleFiber_card hp hn, triangleFiber_card hp hm,
    triangleFiber_card (inv_ne_zero hp) hn, triangleFiber_card (inv_ne_zero hp) hm]
  · ring
  · refine Finset.disjoint_left.mpr fun p ha hb ↦ hzi ?_
    exact ((mem_nthRootsFinset hn _).mp (Finset.mem_product.mp ha).1).symm.trans
      ((mem_nthRootsFinset hn _).mp (Finset.mem_product.mp hb).1)

#print axioms sixthExceptional
#print axioms triangleTorsion_iff
#print axioms triangleTorsion_two
#print axioms triangleOrder_eighteen
#print axioms ofTorsionPower
#print axioms cubicTorsion_iff
#print axioms diagonalSolutions_iff
#print axioms triangleFiber_card
#print axioms diagonalSolutions_card

end EffectiveMordellLangAndChabauty
