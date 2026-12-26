import AffineShiftedStrip.KlPolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

namespace AffineShiftedStrip.Kloosterman
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
open scoped Classical

variable {K : Type} [Field K]
abbrev Places (g : K[X]) := ↥(normalizedFactors g).toFinset
def place (g : K[X]) (i : Places g) : K[X] := i.val
def exponent (g : K[X]) (i : Places g) := (normalizedFactors g).count i.val

theorem placeData (g : K[X]) (i : Places g) :
    (place g i).Monic ∧ Irreducible (place g i) ∧ 0 < exponent g i := by
  have hi : i.val ∈ normalizedFactors g := Multiset.mem_toFinset.mp i.property
  have hp := irreducible_of_normalized_factor _ hi
  exact ⟨(normalize_eq_self_iff_monic hp.ne_zero).mp (normalize_normalized_factor _ hi),
    hp, Multiset.count_pos.mpr hi⟩

theorem coprimePlaces (g : K[X]) : Pairwise (Function.onFun IsCoprime (place g)) := by
  intro i j h
  obtain ⟨hi,pi,_⟩ := placeData g i
  obtain ⟨hj,pj,_⟩ := placeData g j
  exact pi.coprime_iff_not_dvd.mpr fun d =>
    h (Subtype.ext (eq_of_monic_of_associated hi hj (pi.associated_of_dvd pj d)))

theorem placeProduct {g : K[X]} (hg : g.Monic) :
    ∏ i : Places g, place g i ^ exponent g i = g := by
  refine eq_of_monic_of_associated (monic_prod_of_monic _ _ fun i _ =>
    (placeData g i).1.pow _) hg ?_
  unfold place exponent Places
  rw [prod_coe_sort _ (fun p => p ^ (normalizedFactors g).count p), ← prod_multiset_count]
  exact prod_normalizedFactors hg.ne_zero

/-- Transport with a separate modulus variable, so the dependent character
and its primitive hypothesis are rewritten together. -/
theorem momentAlong {ι : Type} [Fintype ι] [Fintype K]
    (p : ι → K[X]) (e : ι → ℕ)
    (hm : ∀ i, (p i).Monic) (hp : ∀ i, Irreducible (p i))
    (hc : Pairwise (Function.onFun IsCoprime p))
    (g : K[X]) (he : (∏ i, p i ^ e i) = g)
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (ψ : AddChar (AdjoinRoot g) ℂ) (hψ : ψ.IsPrimitive) :
    (∑ a, ∑ b, ‖kl ψ a b‖^4) ≤
      (∏ i, (((e i)+2).choose 2 : ℝ)) * (Fintype.card (AdjoinRoot g) : ℝ)^4 *
      ∏ i, ((Fintype.card K ^ (p i).natDegree : ℕ) : ℝ)^(e i/3) := by
  subst g
  exact polynomialFourthMoment p e hm hp hc ψ hψ

theorem monicFourthMoment [Fintype K] {g : K[X]} (hg : g.Monic)
    (ψ : AddChar (AdjoinRoot g) ℂ) (hψ : ψ.IsPrimitive) :
    letI : Fintype (AdjoinRoot g) :=
      Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
    (∑ a, ∑ b, ‖kl ψ a b‖^4) ≤
      (∏ i, ((exponent g i+2).choose 2 : ℝ)) * (Fintype.card (AdjoinRoot g) : ℝ)^4 *
      ∏ i, ((Fintype.card K ^ (place g i).natDegree : ℕ) : ℝ)^(exponent g i/3) := by
  let : Fintype (AdjoinRoot g) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  exact momentAlong (place g) (exponent g) (fun i => (placeData g i).1)
    (fun i => (placeData g i).2.1) (coprimePlaces g) g (placeProduct hg) ψ hψ

/-- Uniform finite truncation, with at most q^i candidates of degree i.
A Möbius weight enters only through its modulus. -/
theorem mobiusTail {α : Type*} (q : ℝ) (hq : 1 < q) (B N : ℕ)
    (s : ℕ → Finset α) (μ : α → ℂ)
    (hm : ∀ a, ‖μ a‖ ≤ 1) (hc : ∀ i, ((s i).card : ℝ) ≤ q^i) :
    ‖∑ i ∈ Ico (B+1) N, ∑ a ∈ s i, μ a / ((q:ℂ)^i)^2‖ ≤
      q⁻¹ ^ (B+1) / (1-q⁻¹) := by
  have hp : 0 < q := by linarith
  have hi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  calc
    _ ≤ ∑ i ∈ Ico (B+1) N, q⁻¹ ^ i := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      calc
        _ ≤ ∑ _a ∈ s i, 1 / (q^i)^2 := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le]
          exact div_le_div_of_nonneg_right (hm a) (sq_nonneg _)
        _ = ((s i).card:ℝ) / (q^i)^2 := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        _ ≤ q^i / (q^i)^2 := div_le_div_of_nonneg_right (hc i) (sq_nonneg _)
        _ = _ := by rw [inv_pow]; field_simp
    _ ≤ _ := by
      by_cases h : B+1 ≤ N
      · rw [geom_sum_Ico hi.ne h, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
      · rw [Ico_eq_empty_of_le (by omega),sum_empty]
        exact div_nonneg (by positivity) (by linarith)

end
end AffineShiftedStrip.Kloosterman
