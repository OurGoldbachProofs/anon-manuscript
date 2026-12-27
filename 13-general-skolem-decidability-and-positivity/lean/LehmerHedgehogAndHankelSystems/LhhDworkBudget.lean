module
public import LehmerHedgehogAndHankelSystems.LhhDworkShift
public import LehmerHedgehogAndHankelSystems.LhhHankelBudget
public import LehmerHedgehogAndHankelSystems.LhhHankelScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries Finset

noncomputable section

/-- Remove one coefficient at the origin. -/
def seriesTail (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 1) F

lemma seriesTail_eq (F : PowerSeries ℚ) : X * seriesTail F = F - C (constantCoeff F) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one X, coeff_X_pow_mul, seriesTail, coeff_mk, map_sub, coeff_C, ite_eq_right
      (Nat.succ_ne_zero n), sub_zero]

lemma rational_seriesTail {F : PowerSeries ℚ} (h : IsRational F) :
    IsRational (seriesTail F) := by
  obtain ⟨Q,A,hQ,he⟩ := h
  refine ⟨Q * Polynomial.X, A - Q * Polynomial.C (constantCoeff F),
    mul_ne_zero hQ Polynomial.X_ne_zero, ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_X, mul_assoc, seriesTail_eq, mul_sub, he,
    Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]

lemma seriesTail_hankel (F : PowerSeries ℚ) (N : ℕ) :
    hankel N (seriesTail F) = shiftedHankel N 1 F := by
  ext i j
  simp only [hankel, shiftedHankel, hankelMinor, Matrix.of_apply, seriesTail, coeff_mk]
  rw [add_right_comm]

variable (q : ℕ) [hq : Fact q.Prime]

theorem residue_not_rational {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b) (hb : (b : ZMod q) ≠ 0) : ¬ IsRational F := by
  intro hf
  obtain ⟨L, hL⟩ := (kronecker_iff _).mp (rational_seriesTail hf)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (L + 1) hq.out.one_lt
  have hr' : 0 < r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at hr
    omega
  let N := q ^ r - 1
  have hm : N + 1 = q ^ r := Nat.sub_add_cancel (pow_pos hq.out.pos r)
  have hx := shifted_residue_hankel_loss q h hb hr' hm
  have he : hankel N (seriesTail F) =
      (Matrix.of fun i j : Fin (N+1) => coeff (i.val + j.val + 1) F) := by
    ext i j
    simp only [hankel, Matrix.of_apply, seriesTail, coeff_mk]
  specialize hL N (by omega)
  rw [he] at hL
  exact hx.1 hL

theorem residue_no_budget {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b) (hb : (b : ZMod q) ≠ 0) : ¬ Budget F :=
  fun hc => residue_not_rational q h hb ((budget_iff F).mp hc)

/-- The constant terms may all cancel. A nonzero linear coefficient already
rules out a positive total budget for any finite set of selected places. -/
theorem artinMixture_no_budget {ι : Type*} (I : Finset ι) (w : ι → ℤ)
    (S : ι → Finset ℕ) (G : ι → ℕ → PowerSeries ℤ)
    (hp : ∀ i ∈ I, ∀ p ∈ S i, Nat.Prime p)
    (hg : ∀ i ∈ I, ∀ p ∈ S i, constantCoeff (G i p) = 0)
    (h1 : ∑ i ∈ I, w i * ∑ p ∈ S i, coeff 1 (G i p) ≠ 0) :
    ¬ Budget (∑ i ∈ I, (w i : PowerSeries ℚ) * ∏ p ∈ S i, artinArgument p (G i p)) := by
  let b := ∑ i ∈ I, w i * ∑ p ∈ S i, coeff 1 (G i p)
  let B := I.sup fun i => (S i).sup id
  obtain ⟨l,hl,hlp⟩ := Nat.exists_infinite_primes (B + b.natAbs + 1)
  have hqS (i : ι) (hi : i ∈ I) : l ∉ S i := by
    intro hv
    have hle : l ≤ B := le_sup_of_le hi (le_sup (f := id) hv)
    omega
  have hb : (b : ZMod l) ≠ 0 := by
    intro he
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    rw [Int.natAbs_natCast] at hd
    have ht := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h1)) hd
    change l ≤ b.natAbs at ht
    omega
  have : Fact l.Prime := ⟨hlp⟩
  have he := exponentialResidues_weighted l I w
    (fun i hi => artinProduct_residues l (S i) (G i) (hp i hi) (hqS i hi) (hg i hi))
  exact residue_no_budget l he hb

lemma outsideLog_one_place {S : Finset ℕ} (hs : q ∉ S) (d : ℚ) :
    -outsideLog S d.den ≤ (padicValRat q d : ℝ) * Real.log q := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq.out.one_le)
  have hden : (d.den.factorization q : ℝ) * Real.log q ≤ outsideLog S d.den := by
    by_cases hd : q ∈ d.den.primeFactors
    · exact single_le_sum (f := fun p => (d.den.factorization p : ℝ) * Real.log p)
        (fun i hi => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast
          (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hi).1).one_le))) (mem_sdiff.mpr ⟨hd, hs⟩)
    rw [← Nat.support_factorization] at hd
    rw [Finsupp.notMem_support_iff.mp hd, Nat.cast_zero, zero_mul]
    exact outsideLog_nonneg _ _
  rw [Nat.factorization_def _ hq.out] at hden
  rw [padicValRat_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
  linarith only [hden, mul_nonneg (Nat.cast_nonneg (α := ℝ) (padicValInt q d.num)) hlog]

/-- The sharp local loss has to be paid either by q's selected rate or
by the moving tail, with no fixed support assumption on the latter. -/
theorem residue_rate_ceiling {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b) (ha : (a : ZMod q) ≠ 0) (hb : (b : ZMod q) ≠ 0)
    {S : Finset ℕ} {arch off : ℝ} {γ : ℕ → ℝ} (hr : HankelRates F S arch off γ) :
    (if q ∈ S then γ q else off) ≤ -Real.log q / (q - 1 : ℝ) := by
  obtain ⟨L, hl⟩ := hr
  obtain ⟨N,hn,hd,he⟩ := (residue_hankel_optimal q h ha hb).2 (L+1)
  let d := (hankel N F).det
  have hc : ((q : ℤ) - 1) * padicValRat q d = -(N : ℤ)^2 := he
  have hc' : ((q : ℝ) - 1) * (padicValRat q d : ℝ) = -(N : ℝ)^2 := by exact_mod_cast hc
  obtain ⟨_,hsel,htail⟩ := hl N (by omega) hd
  have ht : (if q ∈ S then γ q else off) * (N : ℝ)^2 ≤ (padicValRat q d : ℝ) * Real.log q := by
    split
    · next hqS => exact hsel q hqS
    · next hqS => exact htail.trans (outsideLog_one_place q hqS d)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq' : 0 < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hq.out.one_lt)
  apply le_of_mul_le_mul_right (a := (N : ℝ)^2) _ (sq_pos_of_pos hn')
  refine ht.trans_eq ?_
  rw [div_mul_eq_mul_div, eq_div_iff hq'.ne']
  linear_combination Real.log (q : ℝ) * hc'

#print axioms seriesTail_eq
#print axioms rational_seriesTail
#print axioms seriesTail_hankel
#print axioms residue_not_rational
#print axioms residue_no_budget
#print axioms artinMixture_no_budget
#print axioms outsideLog_one_place
#print axioms residue_rate_ceiling

end
end LehmerHedgehogAndHankelSystems

