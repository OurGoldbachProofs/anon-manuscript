import AlgebraicLifting.Macaulay.Criterion

/-! Resultant annihilation and degree-controlled membership in a homogeneous ideal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS

open MvPolynomial Macaulay Finset

variable {n : ℕ} {d : Fin n → ℕ} {t : ℕ}

section Ring
variable {R : Type*} [CommRing R] {f : Fin n → Form n R}

/-- Projection to degree `t` also controls each multiplier. A row of degree
greater than `t` is unused, even though natural subtraction truncates. -/
theorem homogeneous_multipliers (hf : ∀ i, (f i).IsHomogeneous (d i))
    {p : Form n R} (hp : p.IsHomogeneous t) (h : p ∈ Ideal.span (Set.range f)) :
    ∃ g : Fin n → Form n R, (∀ i, (g i).IsHomogeneous (t - d i)) ∧
      (∀ i, t < d i → g i = 0) ∧ ∑ i, g i * f i = p := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  refine ⟨fun i => clip t (d i) (c i),?_,?_,?_⟩
  · intro i
    dsimp only
    rw [← expandLayer_clip]
    exact expandLayer_hom _
  · intro i hi
    exact ite_eq_right (not_le.mpr hi)
  calc
    _ = ∑ i, clip t 0 (c i * f i) := by
      apply sum_congr rfl
      intro i _
      rw [mul_comm (c i),clip_mul (hf i),zero_add,mul_comm]
    _ = clip t 0 (∑ i, c i * f i) := by simp [clip]
    _ = p := by rw [hc,clip_hom hp,ite_eq_left (add_zero _)]

variable [NeZero n]

/-- A specialized annihilator for every monomial in every layer from the
critical one onwards. No invertibility hypothesis is needed here. -/
theorem resultant_monomial_mem (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    {s : Fin n →₀ ℕ} (hs : critical d ≤ s.degree) (a : R) :
    C (macaulayResN d hd f) * monomial s a ∈ Ideal.span (Set.range f) := by
  have h := Ideal.mem_map_of_mem (MvPolynomial.map (specialize d f))
    (universal_annihilates hd (isHomogeneous_monomial (d := s) 1 rfl) hs)
  rw [Ideal.map_span, ← Set.range_comp, Function.comp_def, specialize_forms hf,
    map_mul, map_C, map_monomial, map_one] at h
  have hu := Ideal.mul_mem_left _ (C a) h
  rw [mul_left_comm, C_mul_monomial, mul_one] at hu
  exact hu

/-- A homogeneous Macaulay certificate over arbitrary commutative rings. -/
theorem resultant_certificate (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    {p : Form n R} (hp : p.IsHomogeneous t) (ht : critical d ≤ t) :
    ∃ g : Fin n → Form n R, (∀ i, (g i).IsHomogeneous (t - d i)) ∧
      ∑ i, g i * f i = C (macaulayResN d hd f) * p := by
  have hm : C (macaulayResN d hd f) * p ∈ Ideal.span (Set.range f) := by
    rw [p.as_sum, Finset.mul_sum]
    apply Ideal.sum_mem
    intro s hs
    apply resultant_monomial_mem hd hf
    have he : s.degree = t := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hs)
    exact he.symm ▸ ht
  obtain ⟨g,hg,_,he⟩ := homogeneous_multipliers hf (hp.C_mul _) hm
  exact ⟨g,hg,he⟩

theorem unit_resultant_certificate (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hu : IsUnit (macaulayResN d hd f))
    {p : Form n R} (hp : p.IsHomogeneous t) (ht : critical d ≤ t) :
    ∃ g : Fin n → Form n R, (∀ i, (g i).IsHomogeneous (t - d i)) ∧ ∑ i, g i * f i = p := by
  obtain ⟨g,_,he⟩ := resultant_certificate hd hf hp ht
  have hm : p ∈ Ideal.span (Set.range f) := by
    apply ((Ideal.span (Set.range f)).mul_unit_mem_iff_mem (hu.map C)).mp
    rw [mul_comm]
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨g,he⟩
  obtain ⟨u,h,_,e⟩ := homogeneous_multipliers hf hp hm
  exact ⟨u,h,e⟩

end Ring

variable [NeZero n] {K : Type} [Field K] [IsAlgClosed K] {f : Fin n → Form n K}

/-- Effective homogeneous Nullstellensatz in arbitrary characteristic. -/
theorem homogeneous (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hz : ∀ x : Fin n → K, x ≠ 0 → ∃ i, eval x (f i) ≠ 0)
    {p : Form n K} (hp : p.IsHomogeneous t) (ht : critical d ≤ t) :
    ∃ g : Fin n → Form n K, (∀ i, (g i).IsHomogeneous (t - d i)) ∧ ∑ i, g i * f i = p := by
  apply unit_resultant_certificate hd hf _ hp ht
  rw [isUnit_iff_ne_zero, Ne, macaulay_iff hd hf]
  rintro ⟨x,hx,h⟩
  obtain ⟨i,hi⟩ := hz x hx
  exact hi (h i)

theorem monomial_mem (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hz : ∀ x : Fin n → K, x ≠ 0 → ∃ i, eval x (f i) ≠ 0)
    {s : Fin n →₀ ℕ} (hs : 1 + ∑ i, (d i - 1) ≤ s.degree) (a : K) :
    monomial s a ∈ Ideal.span (Set.range f) := by
  obtain ⟨g,_,he⟩ := homogeneous hd hf hz (isHomogeneous_monomial (d := s) a rfl)
    (by delta critical; rwa [add_comm])
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨g,he⟩

end AlgebraicLifting.EffectiveNS
