import AlgebraicLifting.Core.JetIndependence
import AlgebraicLifting.Core.LatticeSimplex

/-! # The Hilbert function proof of the weighted bound -/
noncomputable section
namespace AlgebraicLifting.Core.Simplex
open MvPolynomial Filter Topology Finset Submodule
variable {ι S K : Type} [Field K]

theorem product_bound (w : ι → ℕ) (p q : MvPolynomial ι K) {a b : ℕ}
    (hp : weightedTotalDegree w p ≤ a) (hq : weightedTotalDegree w q ≤ b) :
    weightedTotalDegree w (p*q) ≤ a+b := by
  classical
  apply Finset.sup_le
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  rw [map_add]
  exact Nat.add_le_add ((le_weightedTotalDegree w hx).trans hp)
    ((le_weightedTotalDegree w hy).trans hq)

theorem unit_bound (w : ι → ℕ) : weightedTotalDegree w (1 : MvPolynomial ι K) ≤ 0 := by
  classical
  simp [weightedTotalDegree]

theorem power_bound (w : ι → ℕ) (p : MvPolynomial ι K) {d : ℕ}
    (h : weightedTotalDegree w p ≤ d) (n : ℕ) :
    weightedTotalDegree w (p^n) ≤ n*d := by
  induction n with
  | zero => simpa using (unit_bound (K := K) w)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact product_bound _ _ _ ih h

variable [Fintype ι]

theorem mon_bound (w D : ι → ℕ) (f : ι → MvPolynomial ι K)
    (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i) (a : ι → ℕ) :
    weightedTotalDegree w (mon f a) ≤ ∑ i, a i * D i := by
  classical
  unfold mon
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact unit_bound w
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact product_bound _ _ _ (power_bound _ _ (hd i) _) ih

variable [Fintype S]

theorem space_bound (w : ι → ℕ) (hw : ∀ i, 0 < w i) (N : ℕ)
    (v : S → MvPolynomial ι K) (hi : LinearIndependent K v)
    (hd : ∀ s, weightedTotalDegree w (v s) ≤ N) :
    Fintype.card S ≤ count w N := by
  classical
  let _ := finite w hw N
  let _ := Fintype.ofFinite (Points w N)
  let g (a : Points w N) := mon (X : ι → MvPolynomial ι K) a.val
  let V := span K (Set.range g)
  have hle : span K (Set.range v) ≤ V := by
    apply span_le.mpr
    rintro _ ⟨s,rfl⟩
    rw [(v s).as_sum]
    refine V.sum_mem fun e he => ?_
    suffices term e ∈ V by
      simpa only [term, smul_monomial, smul_eq_mul, mul_one] using V.smul_mem ((v s).coeff e) this
    have h := (le_weightedTotalDegree w he).trans (hd s)
    rw [Finsupp.weight_eq_sum] at h
    refine subset_span ⟨⟨fun i => e i,h⟩,?_⟩
    change mon (X : ι → MvPolynomial ι K) (fun i => e i) = term e
    rw [mon_X]
    exact congrArg term (Finsupp.equivFunOnFinite.symm_apply_apply e)
  have hfin : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range g)
  rw [linearIndependent_iff_card_eq_finrank_span.mp hi, count, Nat.card_eq_fintype_card]
  refine (Submodule.finrank_mono hle).trans ((finrank_span_le_card (Set.range g)).trans ?_)
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

variable [DecidableEq ι]

theorem positive_budget (w D : ι → ℕ) (hw : ∀ i, 0 < w i) (f : ι → MvPolynomial ι K)
    (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i) (x : ι → K)
    (hj : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) (i : ι) : 0 < D i := by
  by_contra! hh
  apply hj
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp only [Matrix.of_apply]
  suffices pderiv j (f i) = 0 by rw [this,map_zero]
  rw [(f i).as_sum,map_sum]
  refine sum_eq_zero fun e he => ?_
  have he₀ : e = 0 := by
    ext k
    exact Nat.eq_zero_of_le_zero ((Finsupp.le_weight w (hw k).ne' _).trans
      ((le_weightedTotalDegree w he).trans ((hd i).trans hh)))
  rw [he₀]
  simp [monomial_eq]

omit [DecidableEq ι] in
theorem compare (w D : ι → ℕ) (hw : ∀ i, 0 < w i) (hD : ∀ i, 0 < D i) (n r : ℕ)
    (h : ∀ N, n * count D N ≤ count w (N+r)) :
    n * ∏ i, w i ≤ ∏ i, D i := by
  let A := n * ∏ i, w i
  let B := ∏ i, D i
  let m := Fintype.card ι
  have hh : (A:ℝ) * (1 / (m.factorial : ℝ)) ≤ (B:ℝ) * (1 / (m.factorial : ℝ)) := by
    apply le_of_tendsto_of_tendsto ((volume D hD 0).const_mul (A:ℝ))
      ((volume w hw r).const_mul (B:ℝ))
    refine Eventually.of_forall fun N => ?_
    dsimp only [Nat.add_zero]
    rw [← mul_div_assoc,← mul_div_assoc,← Nat.cast_mul,← Nat.cast_mul]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    unfold A B
    refine le_trans (le_of_eq ?_) (le_trans (Nat.mul_le_mul_right
      ((∏ i, w i) * ∏ i, D i) (h N)) (le_of_eq ?_)) <;> ring
  have hpos : 0 < (1 / (m.factorial : ℝ)) := by positivity
  exact Nat.cast_le.mp (le_of_mul_le_mul_right hh hpos)

/-- Independent proof by interpolation, the growth of the weighted
polynomial spaces, and the leading volume of a lattice simplex. -/
theorem weighted_bound (f : ι → MvPolynomial ι K) (w D : ι → ℕ)
    (hw : ∀ i, 0 < w i) (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i)
    (x : S → ι → K) (hx : Function.Injective x) (hz : ∀ s i, eval (x s) (f i) = 0)
    (hj : ∀ s, (Matrix.of fun i j => eval (x s) (pderiv j (f i))).det ≠ 0) :
    Fintype.card S * ∏ i, w i ≤ ∏ i, D i := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨u⟩ := h
    have hD := positive_budget w D hw f hd _ (hj u)
    choose p hp using fun a => interpolate x hx (fun s => if s = a then 1 else 0)
    let r := univ.sup fun a => weightedTotalDegree w (p a)
    apply compare w D hw hD _ r
    intro N
    let _ := finite D hD N
    let _ := Fintype.ofFinite (Points D N)
    have hi := interpolate_independent f x hz hj p (fun s a => congrFun (hp a) s)
      (fun a : Points D N => a.val) Subtype.val_injective
    rw [count,Nat.card_eq_fintype_card, ← Fintype.card_prod]
    apply space_bound w hw _ _ hi
    intro z
    rw [Nat.add_comm]
    exact product_bound w _ _ (le_sup (f := fun a => weightedTotalDegree w (p a)) (mem_univ z.1))
      ((mon_bound w D f hd z.2.val).trans z.2.property)

theorem weighted_count (f : ι → MvPolynomial ι K) (w D : ι → ℕ)
    (hw : ∀ i, 0 < w i) (hd : ∀ i, weightedTotalDegree w (f i) ≤ D i) :
    Finite (SimpleZeros f) ∧ Nat.card (SimpleZeros f) * ∏ i, w i ≤ ∏ i, D i := by
  have hw' := prod_pos (s := univ) (fun i _ => hw i)
  have h := finiteOfFamily (SimpleZeros f) ((∏ i, D i) / ∏ i, w i) (fun x hx =>
    (Nat.le_div_iff_mul_le hw').mpr (weighted_bound f w D hw hd (fun a => (x a).val)
      (Subtype.val_injective.comp hx) (fun a => (x a).property.1) (fun a => (x a).property.2)))
  exact ⟨h.1, (Nat.le_div_iff_mul_le hw').mp h.2⟩

end AlgebraicLifting.Core.Simplex
