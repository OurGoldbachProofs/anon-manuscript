import AlgebraicLifting.MixedVolume.BlockDegrees

/-! # A common affine chart for finitely many projective points

Choose one linear form per block that is nonzero at every point. Its
normalization to one supplies one additional affine equation. -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open Finset MvPolynomial
variable {γ β K S : Type} [Field K] [Fintype γ] [DecidableEq β]

def blockForm (τ : γ → β) (a : γ → K) (j : β) : MvPolynomial γ K :=
  ∑ i, C ((blockWeight τ j i : K) * a i) * X i

def chartSum (τ : γ → β) (a x : γ → K) (j : β) : K :=
  ∑ i, (blockWeight τ j i : K) * a i * x i

theorem eval_blockForm (τ : γ → β) (a x : γ → K) (j : β) :
    eval x (blockForm τ a j) = chartSum τ a x j := by
  simp [blockForm, chartSum]

theorem blockForm_ne (τ : γ → β) (a : γ → K) (j : β)
    (ha : ∃ i, τ i = j ∧ a i ≠ 0) : blockForm τ a j ≠ 0 := by
  classical
  obtain ⟨i, hi, hn⟩ := ha
  intro he
  have hz := congrArg (eval (Pi.single i 1)) he
  rw [eval_blockForm, chartSum, sum_eq_single i] at hz
  · simp [blockWeight, hi, hn] at hz
  · exact fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

theorem avoidHyperplanes [Fintype S] [Fintype β] [Infinite K]
    (τ : γ → β) (x : S → γ → K) (hx : ∀ s j, ∃ i, τ i = j ∧ x s i ≠ 0) :
    ∃ a : γ → K, ∀ s j, chartSum τ a (x s) j ≠ 0 := by
  classical
  let p := ∏ s, ∏ j, blockForm τ (x s) j
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun s _ =>
    prod_ne_zero_iff.mpr fun j _ => blockForm_ne _ _ _ (hx s j)
  obtain ⟨a, ha⟩ : ∃ a : γ → K, eval a p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun z => (h z).trans (map_zero _).symm)
  simp only [p, map_prod, eval_blockForm, prod_ne_zero_iff] at ha
  refine ⟨a, fun s j => ?_⟩
  have he : chartSum τ a (x s) j = chartSum τ (x s) a j :=
    sum_congr rfl fun i _ => by ring
  rw [he]
  exact ha s (mem_univ _) j (mem_univ _)

theorem chart_normalize (τ : γ → β) (a x : γ → K)
    (hx : ∀ j, chartSum τ a x j ≠ 0) (j : β) :
    chartSum τ a (rescale τ (fun k => (chartSum τ a x k)⁻¹) x) j = 1 := by
  refine Eq.trans ?_ (inv_mul_cancel₀ (hx j))
  conv =>
    rhs
    arg 2
    unfold chartSum
  rw [mul_sum, chartSum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : τ i = j
  · simp only [rescale, hi]
    ring
  simp [blockWeight, hi]

theorem chart_degree (τ : γ → β) (a : γ → K) (j k : β) :
    blockDegree τ k (blockForm τ a j - 1) ≤ (Pi.single j 1 : β → ℕ) k := by
  classical
  apply Finset.sup_le
  intro m hm
  rcases mem_union.mp (support_sub _ _ _ hm) with hm | hm
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (support_sum hm)
    by_cases h : τ i = j
    · rw [C_mul_X_eq_monomial] at hi
      have he := mem_singleton.mp (support_monomial_subset hi)
      rw [he, Finsupp.weight_single, one_smul]
      simp [blockWeight, h, Pi.single_apply, eq_comm]
    · simp [blockWeight, h] at hi
  · have he : m = 0 := by simpa using hm
    simp [he]

theorem chart_pderiv (τ : γ → β) (a x : γ → K) (j : β) (i : γ) :
    eval x (pderiv i (blockForm τ a j - 1)) = (blockWeight τ j i : K) * a i := by
  classical
  simp [blockForm, pderiv_X, Pi.single_apply, mul_ite]

theorem chart_pairing (τ : γ → β) (a x : γ → K) (j k : β) (hx : chartSum τ a x k = 1) :
    (∑ i, eval x (pderiv i (blockForm τ a j - 1)) * ((blockWeight τ k i : K) * x i)) =
      if j = k then 1 else 0 := by
  simp_rw [chart_pderiv]
  by_cases h : j = k
  · subst j
    rw [ite_eq_left rfl, ← hx]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : τ i = k <;> simp [blockWeight, hi]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro i _
  by_cases hi : τ i = j
  · simp [blockWeight, hi, h]
  simp [blockWeight, hi]

theorem chart_coefficient {ι : Type} [Fintype β] [Fintype ι]
    (τ : ι → β) (d : ι → β → ℕ) :
    multihomCoeff (Sum.elim id τ) (Sum.elim (fun j => Pi.single j 1) d) =
      multihomCoeff τ d := by
  have he (s : Finset β) : (∏ j ∈ s, (X j : MvPolynomial β ℕ)) =
      monomial (∑ j ∈ s, Finsupp.single j 1) 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj, ih]
      change monomial _ 1 * monomial _ 1 = _
      rw [monomial_mul_monomial, one_mul]
  unfold multihomCoeff blockPowers
  rw [Fintype.prod_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Pi.single_apply, apply_ite C,
    map_one, map_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [he, coeff_monomial_mul, one_mul]

end AlgebraicLifting.MixedVolume
