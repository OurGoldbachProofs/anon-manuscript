import AlgebraicLifting.Resultants.ResultantCriterion
import AlgebraicLifting.Resultants.CriticalSocle

/-! From a chartwise identity to an exact integral equation in critical degree. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S] {d : Fin 3 → ℕ}

theorem saturation_descent (I : Ideal (Form R)) {D : ℕ} (hs : ∀ n ≥ D, noSocle I n)
    (k : Fin 3 → ℕ) {n : ℕ} {p : Form R} (hp : p.IsHomogeneous n)
    (hn : D ≤ n) (hm : ∀ i, X i ^ k i * p ∈ I) : p ∈ I := by
  by_cases h : ∃ i, k i = 0
  · obtain ⟨i,hi⟩ := h
    simpa [hi] using hm i
  push Not at h
  apply hs n hn p hp
  intro j
  let l := fun i => if i = j then k i - 1 else k i
  refine saturation_descent I hs l ((isHomogeneous_X R _).mul hp) (by omega) ?_
  intro i
  by_cases e : i = j
  · subst i
    rw [show l j = k j - 1 by simp [l], ← mul_assoc, ← pow_succ,Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (h j))]
    exact hm j
  rw [show l i = k i from ite_eq_right e,mul_left_comm]
  exact I.mul_mem_left _ (hm i)
termination_by ∑ i, k i
decreasing_by
  apply sum_lt_sum
  · intro i _
    split_ifs <;> omega
  refine ⟨j,mem_univ _,?_⟩
  simp only [↓reduceIte]
  have hj : k j ≠ 0 := fun e => h ⟨j,e⟩
  omega

theorem eval_over_map (φ : Form R →+* S) (p : Form R) :
    eval (fun j => φ (X j)) (MvPolynomial.map (φ.comp C) p) = φ p := by
  rw [← eval₂_eq_eval_map]
  simpa only [coe_eval₂Hom, eval₂_eta] using (map_eval₂Hom C X φ p).symm

theorem vanish_at_unit (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (φ : Form R →+* S)
    (hz : ∀ i, φ (f i) = 0) {j : Fin 3} (hj : IsUnit (φ (X j))) :
    φ (C (macaulayRes d hd f)) = 0 := by
  obtain ⟨t,ht⟩ := hj.exists_left_inv
  let x : Fin 3 → S := fun i => φ (X i)
  change φ.comp C (macaulayRes d hd f) = 0
  rw [map_macaulayRes]
  apply chart_zero hd (fun i => (hf i).map _) (x := t • x) (k := j) _ ht
  intro i
  rw [((hf i).map _).eval_smul,eval_over_map,hz,mul_zero]

theorem eventual_elimination (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (j : Fin 3) :
    ∃ n : ℕ, X j ^ n * C (macaulayRes d hd f) ∈ Ideal.span (Set.range f) := by
  let I := Ideal.span (Set.range f)
  let π := Ideal.Quotient.mk I
  let x := π (X j)
  let S := Localization.Away x
  let φ := algebraMap (Form R ⧸ I) S
  have hz (i : Fin 3) : (φ.comp π) (f i) = 0 := by
    have hm : π (f i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    rw [RingHom.comp_apply,hm,map_zero]
  have hu : IsUnit ((φ.comp π) (X j)) := IsLocalization.Away.algebraMap_isUnit x
  have hh := vanish_at_unit hd hf (φ.comp π) hz hu
  rw [RingHom.comp_apply] at hh
  obtain ⟨a,ha⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) S _).mp hh
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp a.property
  refine ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π _ = 0
  rw [map_mul,map_pow,show π (X j) = x from rfl,hn]
  exact ha

theorem generic_specialize (d : Fin 3 → ℕ) : specialize d (genericForm d) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  intro a
  rw [specialize,eval₂Hom_X',genericForm,coeff_expandLayer]
  rfl

theorem universal_annihilates (hd : ∀ i, 0 < d i) {n : ℕ}
    {p : Form (CoefRing d)} (hp : p.IsHomogeneous n) (hn : critical d ≤ n) :
    C (universalRes d hd) * p ∈ Ideal.span (Set.range (genericForm d)) := by
  choose k hk using eventual_elimination hd (generic_hom d)
  refine saturation_descent _ (fun _ h => noSocle_generic h) k (hp.C_mul _) hn ?_
  intro i
  have he := hk i
  rw [macaulayRes,generic_specialize,RingHom.id_apply] at he
  rw [← mul_assoc]
  exact Ideal.mul_mem_right _ _ he

theorem universal_elimination (hd : ∀ i, 0 < d i) (j : Fin 3) :
    C (universalRes d hd) * X j ^ critical d ∈ Ideal.span (Set.range (genericForm d)) :=
  universal_annihilates hd (isHomogeneous_X_pow _ _) le_rfl

/-- The same degree bound survives specialization to any commutative ring. -/
theorem macaulay_elimination (hd : ∀ i, 0 < d i) {f : Fin 3 → Form R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (j : Fin 3) :
    C (macaulayRes d hd f) * X j ^ critical d ∈ Ideal.span (Set.range f) := by
  have hm := Ideal.mem_map_of_mem (MvPolynomial.map (specialize d f)) (universal_elimination hd j)
  rw [Ideal.map_span,← Set.range_comp,Function.comp_def,specialize_forms hf,
    map_mul,map_C,map_pow,map_X] at hm
  exact hm

end AlgebraicLifting.Resultants
