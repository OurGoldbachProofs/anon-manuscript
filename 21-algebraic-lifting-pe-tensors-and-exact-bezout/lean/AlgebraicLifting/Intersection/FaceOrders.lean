import AlgebraicLifting.Intersection.FaceDescent

/-! # Measuring poles on an algebraic function field

A valuation containing the constants and excluding a transcendental element
exists by integral closure. The values on its algebraic extension have rational
orders. A single root of the parameter clears all denominators. -/
noncomputable section
namespace AlgebraicLifting.Intersection
open MixedVolume

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]

theorem exists_pole {t : E} (ht : Transcendental K t) :
    ∃ A : ValuationSubring E, A.valuation.IsTrivialOn K ∧ 1 < A.valuation t := by
  let R := (integralClosure K E).toSubring
  have hn : t ∉ R := fun h => ht ((show IsIntegral K t from h).isAlgebraic)
  have hi : IsIntegrallyClosedIn R E :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure K E) E)
  obtain ⟨A,hA,htA⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  refine ⟨A, ⟨fun c hc => ?_⟩, lt_of_not_ge fun h => htA (A.mem_of_valuation_le_one t h)⟩
  have hv (z : K) : A.valuation (algebraMap K E z) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (hA ((integralClosure K E).algebraMap_mem z))
  have hinv := hv c⁻¹
  rw [map_inv₀, map_inv₀] at hinv
  exact le_antisymm (hv c) ((inv_le_one₀ (pos_iff_ne_zero.mpr
    (A.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hc)))).mp hinv)

theorem rational_order (A : ValuationSubring E) [A.valuation.IsTrivialOn K]
    {t x : E} (ht : 1 < A.valuation t) (hx : x ≠ 0)
    (ha : IsAlgebraic (IntermediateField.adjoin K {t}) x) :
    ∃ (n : ℕ) (m : ℤ), 0 < n ∧ A.valuation x ^ n = A.valuation t ^ m := by
  obtain ⟨n,r,hn,_,he⟩ := A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic ha
  obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp r.property
  change A.valuation x ^ n = A.valuation (r : E) at he
  rw [hpq] at he
  have hne : Polynomial.aeval t p / Polynomial.aeval t q ≠ 0 :=
    A.valuation.ne_zero_iff.mp (he ▸ pow_ne_zero _ (A.valuation.ne_zero_iff.mpr hx))
  have hp : p ≠ 0 := by intro h; simp [h] at hne
  have hq : q ≠ 0 := by intro h; simp [h] at hne
  have ht0 : A.valuation t ≠ 0 := (zero_lt_one.trans ht).ne'
  refine ⟨n, (p.natDegree : ℤ) - q.natDegree, hn, ?_⟩
  rw [he, map_div₀,
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ ht hp,
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ ht hq,
    zpow_sub₀ ht0, zpow_natCast, zpow_natCast]

theorem clear_order (A : ValuationSubring E) {x t π : E} {n d : ℕ} {m : ℤ}
    (hn : 0 < n) (he : A.valuation x ^ n = A.valuation t ^ m)
    (hπ : π ^ d = t⁻¹) (hnd : n ∣ d) :
    ∃ w : ℤ, A.valuation x = A.valuation π ^ w := by
  obtain ⟨k,rfl⟩ := hnd
  refine ⟨-((k : ℤ) * m), ?_⟩
  apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
  rw [he, ← zpow_natCast, ← zpow_mul, show -(↑k * m) * (n : ℤ) = (↑(n * k : ℕ) : ℤ) * (-m)
    by push_cast; ring, zpow_mul, zpow_natCast, ← map_pow, hπ, map_inv₀, inv_zpow, zpow_neg,
    inv_inv]

theorem curve_orders [Fintype ι] [IsAlgClosed E] (x : ι → E) (hx : ∀ i, x i ≠ 0)
    (j : ι) (ht : Transcendental K (x j))
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin K {x j}) E) :
    ∃ (A : ValuationSubring E) (π : E) (w : ι → ℤ),
      A.valuation.IsTrivialOn K ∧ π ≠ 0 ∧ A.valuation π < 1 ∧ w ≠ 0 ∧
        ∀ i, A.valuation (x i) = A.valuation π ^ w i := by
  obtain ⟨A,hA,hpole⟩ := exists_pole ht
  choose n m hn he using fun i => rational_order A hpole (hx i) (ha.isAlgebraic _)
  let d := ∏ i, n i
  have hd : 0 < d := Finset.prod_pos fun i _ => hn i
  obtain ⟨π,hπ⟩ := IsAlgClosed.exists_pow_nat_eq (x j)⁻¹ hd
  have hπ0 : π ≠ 0 := by
    intro hz
    rw [hz,zero_pow hd.ne'] at hπ
    exact inv_ne_zero (hx j) hπ.symm
  have hπ1 : A.valuation π < 1 := by
    apply lt_of_not_ge
    intro h
    have hv := one_le_pow₀ h (n := d)
    rw [← map_pow,hπ,map_inv₀] at hv
    exact (inv_lt_one_of_one_lt₀ hpole).not_ge hv
  choose w hw using fun i => clear_order A (hn i) (he i) hπ
    (Finset.dvd_prod_of_mem n (Finset.mem_univ i))
  refine ⟨A,π,w,hA,hπ0,hπ1,?_,hw⟩
  intro h
  exact hpole.ne (by simpa [h] using (hw j).symm)

end AlgebraicLifting.Intersection
