import AlgebraicLifting.Macaulay.Endpoint
import AlgebraicLifting.Macaulay.RegularFamily

/-! Elimination in critical degree, including exceptional specializations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]
variable {S : Type*} [CommRing S]

theorem eval_over_map (φ : Form n R →+* S) (p : Form n R) :
    eval (fun j => φ (X j)) (MvPolynomial.map (φ.comp C) p) = φ p := by
  rw [← eval₂_eq_eval_map]
  simpa only [coe_eval₂Hom, eval₂_eta] using (map_eval₂Hom C X φ p).symm

variable [NeZero n]

theorem vanish_at_unit (hd : ∀ i, 0 < d i) {f : Fin n → Form n R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (φ : Form n R →+* S)
    (hz : ∀ i, φ (f i) = 0) {j : Fin n} (hj : IsUnit (φ (X j))) :
    φ (C (macaulayResN d hd f)) = 0 := by
  obtain ⟨t,ht⟩ := hj.exists_left_inv
  let x : Fin n → S := fun i => φ (X i)
  change φ.comp C (macaulayResN d hd f) = 0
  rw [map_macaulayRes]
  apply chart_zero hd (fun i => (hf i).map _) (x := t • x) (k := j) _ ht
  intro i
  rw [((hf i).map _).eval_smul,eval_over_map,hz,mul_zero]

theorem eventual_elimination (hd : ∀ i, 0 < d i) {f : Fin n → Form n R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (j : Fin n) :
    ∃ m : ℕ, X j ^ m * C (macaulayResN d hd f) ∈ Ideal.span (Set.range f) := by
  let I := Ideal.span (Set.range f)
  let π := Ideal.Quotient.mk I
  let x := π (X j)
  let S := Localization.Away x
  let φ := algebraMap (Form n R ⧸ I) S
  have hz (i : Fin n) : (φ.comp π) (f i) = 0 := by
    have hm : π (f i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    rw [RingHom.comp_apply,hm,map_zero]
  have hu : IsUnit ((φ.comp π) (X j)) := IsLocalization.Away.algebraMap_isUnit x
  have hh := vanish_at_unit hd hf (φ.comp π) hz hu
  rw [RingHom.comp_apply] at hh
  obtain ⟨a,ha⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) S _).mp hh
  obtain ⟨m,hn⟩ := (Submonoid.mem_powers_iff _ _).mp a.property
  refine ⟨m,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π _ = 0
  rw [map_mul,map_pow,show π (X j) = x from rfl,hn]
  exact ha

omit [NeZero n] in
theorem generic_specialize (d : Fin n → ℕ) : specialize d (genericForm d) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  intro a
  rw [specialize,eval₂Hom_X',genericForm,coeff_expandLayer]
  rfl

theorem universal_annihilates (hd : ∀ i, 0 < d i) {m : ℕ}
    {p : Form n (CoefRing d)} (hp : p.IsHomogeneous m) (hn : critical d ≤ m) :
    C (universalRes d hd) * p ∈ Ideal.span (Set.range (genericForm d)) := by
  choose k hk using eventual_elimination hd (generic_hom d)
  refine saturation_descent _ (fun _ h => noSocle_generic hd h) k (hp.C_mul _) hn ?_
  intro i
  have he := hk i
  rw [macaulayResN,generic_specialize,RingHom.id_apply] at he
  rw [← mul_assoc]
  exact Ideal.mul_mem_right _ _ he

theorem universal_elimination (hd : ∀ i, 0 < d i) (j : Fin n) :
    C (universalRes d hd) * X j ^ critical d ∈ Ideal.span (Set.range (genericForm d)) :=
  universal_annihilates hd (isHomogeneous_X_pow _ _) le_rfl

/-- The same degree bound survives specialization to any commutative ring. -/
theorem macaulay_elimination (hd : ∀ i, 0 < d i) {f : Fin n → Form n R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (j : Fin n) :
    C (macaulayResN d hd f) * X j ^ critical d ∈ Ideal.span (Set.range f) := by
  have hm := Ideal.mem_map_of_mem (MvPolynomial.map (specialize d f)) (universal_elimination hd j)
  rw [Ideal.map_span,← Set.range_comp,Function.comp_def,specialize_forms hf,
    map_mul,map_C,map_pow,map_X] at hm
  exact hm


end AlgebraicLifting.Macaulay
