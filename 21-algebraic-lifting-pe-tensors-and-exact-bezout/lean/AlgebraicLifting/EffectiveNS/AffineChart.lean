import AlgebraicLifting.Projective.FacetCount
import AlgebraicLifting.ProjectiveEq.Classical

/-! Homogenization in prescribed degrees. The restriction to infinity
is the highest prescribed component, even for a degree drop. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS

open MvPolynomial Projective Projective.Facet Finset

variable {ι K : Type} [Field K] [Fintype ι]
  {d : ℕ} {p : MvPolynomial ι K}

theorem complete_homogeneous (hp : p.totalDegree ≤ d) :
    (complete d p).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro e he
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  apply total_exponent
  rw [← Finsupp.degree_eq_sum]
  exact (le_totalDegree he).trans hp

theorem eval_infinity (hp : p.totalDegree ≤ d) {x : Unit ⊕ ι → K}
    (hx : x (.inl ()) = 0) :
    eval x (complete d p) = eval (x ∘ Sum.inr) (homogeneousComponent d p) := by
  rw [complete, homogeneousComponent_apply, map_sum, map_sum, sum_filter]
  apply sum_congr rfl
  intro e he
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type,
    Fintype.prod_unique, show (default : Unit) = () from rfl, hx, exponent_left,
    ← Finsupp.degree_eq_sum]
  split_ifs with h
  · rw [h, Nat.sub_self, pow_zero, one_mul, eval_monomial,
      Finsupp.prod_fintype _ _ (by simp)]
    rfl
  have hle : e.degree ≤ d := (le_totalDegree he).trans hp
  rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle h)),zero_mul,mul_zero]

theorem in_affine_chart {α : Type} {d : α → ℕ} {f : α → MvPolynomial ι K}
    (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hz : ∀ y : ι → K, y ≠ 0 → ∃ i, eval y (homogeneousComponent (d i) (f i)) ≠ 0)
    {x : Unit ⊕ ι → K} (hx : x ≠ 0) (he : ∀ i, eval x (complete (d i) (f i)) = 0) :
    x (.inl ()) ≠ 0 := by
  intro h
  have hn : x ∘ Sum.inr ≠ 0 := by
    intro hzero
    apply hx
    funext i
    cases i with
    | inl u => cases u; exact h
    | inr i => exact congrFun hzero i
  obtain ⟨i,hi⟩ := hz _ hn
  exact hi ((eval_infinity (hf i) h).symm.trans (he i))

variable [DecidableEq ι]

theorem eval_affine (d : ℕ) (p : MvPolynomial ι K) {x : Unit ⊕ ι → K}
    (hx : x (.inl ()) = 1) :
    eval x (complete d p) = eval (freePart (label ι) Sum.inl x) p := by
  have hk (j : Unit) : Sum.elim id (label ι) (Sum.inl j) = j := rfl
  rw [← eval_dehom hk (fun _ => hx), dehom_complete]

theorem dehom_degree (p : MvPolynomial (Unit ⊕ ι) K) :
    (dehom (label ι) Sum.inl p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [dehom, aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  apply (totalDegree_mul _ _).trans
  rw [show algebraMap K (MvPolynomial ι K) (p.coeff e) = C (p.coeff e) from rfl,
    totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have hu : ∑ i, e i ≤ p.totalDegree := by
    rw [← Finsupp.degree_eq_sum]
    exact le_totalDegree he
  apply le_trans _ hu
  apply sum_le_sum
  intro i _
  cases switch (label ι) Sum.inl i <;> simp

end AlgebraicLifting.EffectiveNS
