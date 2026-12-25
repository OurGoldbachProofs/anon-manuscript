import AffineShiftedStrip.ReducedFractions

namespace AffineShiftedStrip.Sieve
open Polynomial Places Singular Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {K : Type*} [Field K] {k m n : ℕ}

def pad (hm : n ≤ m) (p : Monics K n) : degreeLT K m :=
  let y := monicEquivDegreeLT n p
  ⟨y.val,mem_degreeLT.mpr ((mem_degreeLT.mp y.2).trans_le (Nat.cast_le.mpr hm))⟩

theorem pad_injective (hm : n ≤ m) : Function.Injective (pad (K := K) hm) :=
  fun _ _ he => (monicEquivDegreeLT n).injective (Subtype.ext (congrArg (fun t : degreeLT K m => t.val) he))

theorem pad_translate (hm : n ≤ m) (p : Monics K n) :
    X^n + (pad hm p).val = p.val :=
  congrArg Subtype.val ((monicEquivDegreeLT n).symm_apply_apply p)

variable [Fintype K]

abbrev monicType (K : Type*) [Field K] [Fintype K] (n : ℕ) : Fintype (Monics K n) :=
  Fintype.ofEquiv _ (monicEquiv K n).symm

abbrev residueType (g : Monics K k) : Fintype (AdjoinRoot g.val) :=
  @Fintype.ofEquiv _ _ (monicType K _) (residues g.2.1)

abbrev charType (g : Monics K k) : Fintype (MulChar (AdjoinRoot g.val) ℂ) :=
  let := residueType g
  Fintype.ofFinite _

theorem gauss_size (g : Monics K k) {χ : MulChar (AdjoinRoot g.val) ℂ}
    (hχ : Primitive χ) {η : AddChar K ℂ} (hη : η 1 ≠ 1) :
    let := residueType g
    ‖gaussSum χ (phase η g)‖ ^ 2 = (Fintype.card K:ℝ)^k := by
  let := residueType g
  dsimp only
  rw [gauss_norm_sq hχ (phase_primitive hη g),quotient_size _ g.2.1,g.2.2,Nat.cast_pow]

theorem translated_sum [Fintype (Monics K n)] (hm : n ≤ m) (c : Centre K k)
    (η : AddChar K ℂ) (a : Monics K n → ℂ) :
    ‖∑ p, a p * phase η c.1 (AdjoinRoot.mk c.1.val p.val * c.2)‖ =
      ‖∑ p, a p * frequency η m c (pad hm p)‖ := by
  let := residueType c.1
  let z := phase η c.1 (AdjoinRoot.mk c.1.val (X^n) * c.2)
  have e : (∑ p, a p * phase η c.1 (AdjoinRoot.mk c.1.val p.val * c.2)) =
      z * ∑ p, a p * frequency η m c (pad hm p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_left_comm z]
    congr 1
    exact (congrArg (fun t => phase η c.1 (AdjoinRoot.mk c.1.val t * c.2))
      (pad_translate hm p).symm).trans (by
        rw [map_add,add_mul,AddChar.map_add_eq_mul]
        rfl)
  rw [e,norm_mul,show ‖z‖ = 1 from AddChar.norm_apply _ _,one_mul]

theorem additiveSieve [Fintype (Monics K n)] [Fintype (Centre K k)]
    {η : AddChar K ℂ} (hη : η 1 ≠ 1) (hn : n ≤ m) (hk : 2*k ≤ m)
    (a : Monics K n → ℂ) :
    (∑ c : Centre K k, ‖∑ p, a p * phase η c.1 (AdjoinRoot.mk c.1.val p.val * c.2)‖ ^ 2)
      ≤ (Fintype.card K:ℝ)^m * ∑ p, ‖a p‖ ^ 2 := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  have size : (Fintype.card (degreeLT K m) : ℝ) = (Fintype.card K:ℝ)^m := by
    rw [Fintype.card_congr (degreeLTEquiv K m).toEquiv, Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow]
  rw [← size, ← additiveParseval (pad_injective hn) a]
  exact sum_le_sum_of_injOn (frequency η m) (frequency_injective hη hk).injOn
    (subset_univ _) (fun c _ => le_of_eq (congrArg (· ^ 2) (translated_sum hn c η a)))
    (fun _ _ _ => sq_nonneg _)

/-- Exact primitive-character large sieve for monic polynomials over any finite field.
All finite enumerations are constructed from the field. -/
theorem largeSieve (k n : ℕ) (a : Monics K n → ℂ) :
    let := monicType K n
    let := monicType K k
    (∑ g : Monics K k, let := charType g
      ∑ χ : MulChar (AdjoinRoot g.val) ℂ with Primitive χ,
        ‖∑ p, a p * χ (AdjoinRoot.mk g.val p.val)‖ ^ 2)
      ≤ (Fintype.card K:ℝ)^(max n (2*k)) * ∑ p, ‖a p‖ ^ 2 := by
  let := monicType K n
  let := monicType K k
  let : ∀ g : Monics K k, Fintype (AdjoinRoot g.val) := residueType
  obtain ⟨η,hη⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)
  refine le_trans ?_ (additiveSieve hη (le_max_left n (2*k)) (le_max_right n (2*k)) a)
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun g _ => ?_
  let := charType g
  exact unitBessel (phase_primitive hη g) (fun p : Monics K n => AdjoinRoot.mk g.val p.val) a

end
end AffineShiftedStrip.Sieve
