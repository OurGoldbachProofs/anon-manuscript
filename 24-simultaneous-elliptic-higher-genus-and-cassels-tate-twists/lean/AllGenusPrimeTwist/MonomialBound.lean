import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace AllGenusPrimeTwist.Frequency

open MvPolynomial

variable {ι L S : Type} [Field L]

def values (y : S → ι → L) : MvPolynomial ι L →+* (S → L) :=
  RingHom.pi fun s => eval (y s)

theorem interpolate [Fintype S] (y : S → ι → L) (hy : Function.Injective y) :
    Function.Surjective (values y) := by
  classical
  intro b
  have sep (s t : S) : ∃ p : MvPolynomial ι L, eval (y s) p = 1 ∧
      (s ≠ t → eval (y t) p = 0) := by
    by_cases h : s = t
    · exact ⟨1, map_one _, fun ne => (ne h).elim⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hy.ne h)
    refine ⟨(X i - C (y t i)) * C (y s i - y t i)⁻¹, ?_, fun _ => ?_⟩
    · simp [sub_ne_zero.mpr hi]
    · simp
  choose p hp hq using sep
  refine ⟨∑ s, C (b s) * ∏ t, p s t, ?_⟩
  funext t
  change eval (y t) _ = _
  rw [map_sum, Finset.sum_eq_single t]
  · simp [hp]
  · intro s _ h
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ t) (hq s t h), mul_zero]
  · simp

variable [Fintype ι]

def box (D : ℕ) (y : S → ι → L) (e : ι → Fin (D+1)) : S → L :=
  values y (monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).val) 1)

/-- Degree descent directly in the evaluation image of the perturbed quotient. -/
theorem reduceValues (D : ℕ) (y : S → ι → L) (f : ι → MvPolynomial ι L)
    (hd : ∀ i, (f i).totalDegree ≤ D) (a : L) (ha : a ≠ 0)
    (hz : ∀ s i, eval (y s) (f i) + a * y s i ^ (D+1) = 0)
    (p : MvPolynomial ι L) :
    values y p ∈ Submodule.span L (Set.range (box D y)) := by
  classical
  let V := Submodule.span L (Set.range (box D y))
  induction p using WellFounded.induction (measure (fun p : MvPolynomial ι L => p.totalDegree)).wf with
  | h p ih =>
    rw [p.as_sum, map_sum]
    apply V.sum_mem
    intro e he
    by_cases h : ∀ i, e i < D+1
    · let u : ι → Fin (D+1) := fun i => ⟨e i, h i⟩
      have hu : box D y u ∈ V := Submodule.subset_span (Set.mem_range_self u)
      have eq : values y (monomial e (p.coeff e)) = p.coeff e • box D y u := by
        unfold box
        have heq : (Finsupp.equivFunOnFinite.symm fun i => (u i).val) = e :=
          Finsupp.equivFunOnFinite.symm_apply_apply e
        rw [heq]
        funext s
        change eval (y s) _ = _ * eval (y s) _
        simp [eval_monomial]
      rw [eq]
      exact V.smul_mem _ hu
    push Not at h
    obtain ⟨i, hi⟩ := h
    let b := e - Finsupp.single i (D+1)
    have hb : b + Finsupp.single i (D+1) = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have hdeg : Finsupp.degree b + (D+1) ≤ p.totalDegree := by
      have h₁ : Finsupp.degree e ≤ p.totalDegree := le_totalDegree he
      rwa [← hb, map_add, Finsupp.degree_single] at h₁
    let q := monomial b (p.coeff e) * f i
    have hq : q.totalDegree < p.totalDegree :=
      lt_of_le_of_lt ((totalDegree_mul _ _).trans
        (Nat.add_le_add (totalDegree_monomial_le b _) (hd i)))
        (show Finsupp.degree b + D < p.totalDegree by omega)
    have eq : values y (monomial e (p.coeff e)) = (-a⁻¹) • values y q := by
      have heq : monomial e (p.coeff e) = monomial b (p.coeff e) * X i ^ (D+1) :=
        hb ▸ monomial_add_single (s := b) (n := i) (e := D+1) (a := p.coeff e)
      rw [heq]
      funext s
      change eval (y s) _ = _ * eval (y s) (monomial b (p.coeff e) * f i)
      rw [map_mul, map_pow, eval_X, map_mul, eq_neg_of_add_eq_zero_left (hz s i)]
      field_simp
    rw [eq]
    exact V.smul_mem _ (ih q hq)

theorem perturbedBound [Fintype S] (D : ℕ) (y : S → ι → L) (hy : Function.Injective y)
    (f : ι → MvPolynomial ι L) (hd : ∀ i, (f i).totalDegree ≤ D) (a : L) (ha : a ≠ 0)
    (hz : ∀ s i, eval (y s) (f i) + a * y s i ^ (D+1) = 0) :
    Fintype.card S ≤ (D+1) ^ Fintype.card ι := by
  classical
  have htop : Submodule.span L (Set.range (box D y)) = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨p, rfl⟩ := interpolate y hy b
    exact reduceValues D y f hd a ha hz p
  have h := finrank_span_le_card (R := L) (Set.range (box D y))
  rw [htop, finrank_top, Module.finrank_pi, Set.toFinset_card] at h
  simpa [Fintype.card_fun] using h.trans (Fintype.card_range_le _)

end AllGenusPrimeTwist.Frequency
