import AlgebraicLifting.Core.Exact

/-!
# Linear growth in a deformation parameter

If the parameter is regular and S independent specializations survive
at parameter zero, the first N translates span at least N · |S| dimensions.
The degree filtration bounds the same space by a fixed overhead plus N boxes.
-/
noncomputable section
namespace AlgebraicLifting.Core
open MvPolynomial Finset Submodule

variable {K R S ι : Type} [Field K] [CommRing R] [Algebra K R] [Fintype S]

theorem translatesIndependent (t : R) (p : S → R) (hreg : ∀ a, t * a = 0 → a = 0)
    (hsep : ∀ (c : S → K) (a : R), (∑ s, c s • p s) + t * a = 0 → ∀ s, c s = 0)
    (N : ℕ) : LinearIndependent K (fun z : Fin N × S => t ^ z.1.val * p z.2) := by
  induction N with
  | zero => exact linearIndependent_empty_type
  | succ N ih =>
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let d := fun z : Fin N × S => c (z.1.succ,z.2)
    let a := ∑ z : Fin N × S, d z • (t ^ z.1.val * p z.2)
    have he : (∑ s, c (0,s) • p s) + t * a = 0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at hc
      unfold a d
      rw [Fintype.sum_prod_type]
      simpa only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,
        mul_sum,mul_smul_comm] using hc
    have hz := hsep _ _ he
    simp only [hz,zero_smul,sum_const_zero,zero_add] at he
    have hd := Fintype.linearIndependent_iff.mp ih d (hreg _ he)
    rintro ⟨i,s⟩
    cases i using Fin.cases with
    | zero => exact hz s
    | succ j => exact hd (j,s)

variable [Fintype ι]

def smallBox (D : ι → ℕ) (u : (i : ι) → Fin (D i)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (u i).val

/-- If the exponent is outside the box, one power of t trades for entries
of the same or lower total degree. -/
theorem reduceParameter (E : MvPolynomial ι K →ₐ[K] R) (t : R)
    (f : ι → MvPolynomial ι K) (D : ι → ℕ) (hd : ∀ i, (f i).totalDegree ≤ D i)
    (hz : ∀ i, E (f i) + t * E (X i ^ D i) = 0)
    (M N : ℕ) (V : Submodule K R)
    (h₀ : ∀ e : ι →₀ ℕ, e.degree ≤ M → E (term e) ∈ V)
    (hb : ∀ j : Fin N, ∀ u, t ^ j.val * E (term (smallBox D u)) ∈ V)
    (n : ℕ) (hn : n < N) (p : MvPolynomial ι K) (hp : p.totalDegree ≤ M) :
    t ^ n * E p ∈ V := by
  classical
  induction n generalizing p with
  | zero =>
    rw [pow_zero,one_mul]
    rw [p.as_sum,map_sum]
    apply V.sum_mem
    intro e he
    have h := V.smul_mem (p.coeff e) (h₀ e ((le_totalDegree he).trans hp))
    simpa only [← map_smul,term,smul_monomial,smul_eq_mul,mul_one] using h
  | succ n ih =>
    rw [p.as_sum,map_sum,mul_sum]
    apply V.sum_mem
    intro e he
    by_cases h : ∀ i, e i < D i
    · let u : (i : ι) → Fin (D i) := fun i => ⟨_, h i⟩
      have h₁ := V.smul_mem (p.coeff e) (hb ⟨n+1,hn⟩ u)
      have hu : smallBox D u = e := Finsupp.equivFunOnFinite.symm_apply_apply e
      rw [hu, ← mul_smul_comm, ← map_smul] at h₁
      simpa only [term, smul_monomial,smul_eq_mul,mul_one] using h₁
    push Not at h
    obtain ⟨i,hi⟩ := h
    let b := e - Finsupp.single i (D i)
    have heq : b + Finsupp.single i (D i) = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have hdeg : b.degree + D i ≤ M := by
      have h' : e.degree ≤ M := (le_totalDegree he).trans hp
      rwa [← heq,map_add,Finsupp.degree_single] at h'
    let q := monomial b (p.coeff e) * f i
    have hq : q.totalDegree ≤ M :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_monomial_le _ _) (hd i)).trans hdeg)
    have hm : monomial e (p.coeff e) = monomial b (p.coeff e) * X i ^ D i := by
      exact (congrArg (fun d => monomial d (p.coeff e)) heq.symm).trans monomial_add_single
    have he' : t ^ (n+1) * E (monomial e (p.coeff e)) = -(t ^ n * E q) := by
      rw [hm,map_mul,pow_succ,show E q = _ * _ from map_mul E _ _,
        eq_neg_of_add_eq_zero_left (hz i)]
      ring
    rw [he']
    exact V.neg_mem (ih (by omega) q hq)

theorem parameterBound (E : MvPolynomial ι K →ₐ[K] R) (t : R)
    (f : ι → MvPolynomial ι K) (D : ι → ℕ) (hd : ∀ i, (f i).totalDegree ≤ D i)
    (hz : ∀ i, E (f i) + t * E (X i ^ D i) = 0)
    (p : S → MvPolynomial ι K) (hreg : ∀ a, t * a = 0 → a = 0)
    (hsep : ∀ (c : S → K) (a : R), (∑ s, c s • E (p s)) + t * a = 0 → ∀ s, c s = 0) :
    Fintype.card S ≤ ∏ i, D i := by
  classical
  let M := univ.sup (fun s => (p s).totalDegree)
  let W := {u : ι →₀ ℕ // u.degree ≤ M}
  let _ : Fintype W := (Finsupp.finite_of_degree_le M).fintype
  let N := Fintype.card W + 1
  let B := (i : ι) → Fin (D i)
  let H : W ⊕ (Fin N × B) → R := Sum.elim (fun w => E (term w.val))
    (fun z => t ^ z.1.val * E (term (smallBox D z.2)))
  let V := span K (Set.range H)
  let P : Fin N × S → R := fun z => t ^ z.1.val * E (p z.2)
  have hle : span K (Set.range P) ≤ V := by
    refine span_le.mpr ?_
    rintro _ ⟨z,rfl⟩
    refine reduceParameter E t f D hd hz M N V ?_ ?_ _ z.1.isLt _
      (le_sup (f := fun s => (p s).totalDegree) (mem_univ z.2))
    · exact fun e he => subset_span ⟨.inl ⟨e,he⟩,rfl⟩
    · exact fun j u => subset_span ⟨.inr (j,u),rfl⟩
  have hi : LinearIndependent K P := translatesIndependent t _ hreg hsep N
  have hfin : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range H)
  have hc : Fintype.card (Fin N × S) ≤ Fintype.card (W ⊕ (Fin N × B)) := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi]
    refine (Submodule.finrank_mono hle).trans ((finrank_span_le_card (Set.range H)).trans ?_)
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, B,
    Fintype.card_pi] at hc
  by_contra! hbad
  have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hbad)
  rw [Nat.mul_succ] at hh
  unfold N at hc hh
  omega

end AlgebraicLifting.Core
