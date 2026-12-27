import GaloisEmbeddingAndMassey.WangSpecial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Wang

open NumberField IsDedekindDomain

theorem dyadic_seven_nonsquare (x : ℚ_[2]) : x ^ 2 ≠ 7 := by
  intro h
  have hu : ‖(7 : ℚ_[2])‖ = 1 := by
    exact (Padic.norm_natCast_eq_one_iff (p := 2) (n := 7)).mpr (by decide)
  have hnorm : ‖x‖ ≤ 1 := by
    rw [← h, norm_pow] at hu
    nlinarith
  let y : ℤ_[2] := ⟨x, hnorm⟩
  have hy : y ^ 2 = 7 := PadicInt.coe_inj.mp h
  have hz := congrArg (PadicInt.toZModPow 2) hy
  rw [map_pow, map_ofNat] at hz
  exact (show ∀ z : ZMod (2 ^ 2), z ^ 2 ≠ 7 by decide +kernel) _ hz

local instance nonsquare_seven : Fact (¬IsSquare (7 : ℚ)) := by
  constructor
  rintro ⟨x, hx⟩
  apply dyadic_seven_nonsquare x
  rw [← Rat.cast_pow, sq, ← hx, Rat.cast_ofNat]

abbrev RealQuadratic := QuadraticAlgebra ℚ 7 0

local instance numberField_seven : NumberField RealQuadratic :=
  NumberField.of_module_finite ℚ RealQuadratic

theorem generator_square : (QuadraticAlgebra.omega : RealQuadratic) ^ 2 = 7 := by
  ext <;> norm_num [sq] <;> rfl

theorem finite_base_change (p : ℕ) [Fact p.Prime] {E : Type*} [Field E]
    (f : ℚ_[p] →+* E) (g : RealQuadratic →+* E) : ∃ x : E, x ^ 8 = 16 := by
  by_cases hp : p = 2
  · subst p
    let : Algebra ℚ_[2] E := f.toAlgebra
    have hs := congrArg g generator_square
    rw [map_pow, map_ofNat] at hs
    obtain ⟨i, _, _, hi⟩ := dyadic_adjoin E _ hs
    exact ⟨1 + i, hi⟩
  obtain ⟨x, hx⟩ := odd_local p hp
  exact ⟨f x, by rw [← map_pow, hx, map_ofNat]⟩

/-- Extend the inclusion of the rational field across the two completions,
using continuity of the algebra map for a prime lying over its restriction. -/
theorem finite_completion (w : HeightOneSpectrum (𝓞 RealQuadratic)) :
    ∃ x : w.adicCompletion RealQuadratic, x ^ 8 = 16 := by
  let v := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let p := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact p.val.Prime := ⟨p.property⟩
  let φ := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm
  let ψ := UniformSpace.Completion.mapRingHom _
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ RealQuadratic v w).continuous
  let a := HeightOneSpectrum.adicCompletion.equiv ℚ v
  let b := (HeightOneSpectrum.adicCompletion.equiv RealQuadratic w).symm
  refine finite_base_change p.val ?_ (FinitePlace.embedding w)
  exact b.toRingHom.comp (ψ.comp (a.toRingHom.comp φ.toRingEquiv.toRingHom))

theorem archimedean_completion {L : Type*} [Field L] (v : InfinitePlace L) :
    ∃ x : v.Completion, x ^ 8 = 16 := by
  obtain ⟨x, hx⟩ := real_root
  rcases v.isReal_or_isComplex with h | h
  · let f := (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm
    exact ⟨f x, by rw [← map_pow, hx, map_ofNat]⟩
  · let f := (InfinitePlace.Completion.ringEquivComplexOfIsComplex h).symm
    exact ⟨f (x : ℂ), by rw [← map_pow, ← Complex.ofReal_pow, hx, Complex.ofReal_ofNat, map_ofNat]⟩

theorem everywhere_but_not_global :
    (∀ w : HeightOneSpectrum (𝓞 RealQuadratic),
      ∃ x : w.adicCompletion RealQuadratic, x ^ 8 = 16) ∧
    (∀ v : InfinitePlace RealQuadratic, ∃ x : v.Completion, x ^ 8 = 16) ∧
    (∀ x : RealQuadratic, x ^ 8 ≠ 16) :=
  ⟨finite_completion, archimedean_completion, quadratic_failure⟩

/-- Two labels for elements modulo eighth powers. -/
def Label {K : Type*} [Field K] (a : K) (e : ZMod 2) : Prop :=
  ∃ y : K, (16 : K) ^ e.val * y ^ 8 = a

theorem label_zero {K : Type*} [Field K] (a : K) :
    Label a 0 ↔ ∃ y : K, y ^ 8 = a := by simp [Label]

theorem label_one {K : Type*} [Field K] (a : K) :
    Label a 1 ↔ ∃ y : K, 16 * y ^ 8 = a := by
  simp [Label, show (1 : ZMod 2).val = 1 by decide]

theorem label_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  exact (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide +kernel) e

theorem label_unique {K : Type*} [Field K] (hn : ∀ x : K, x ^ 8 ≠ 16)
    {a : K} (ha : a ≠ 0) {e f : ZMod 2} (he : Label a e) (hf : Label a f) : e = f := by
  have bad : Label a 0 → Label a 1 → False := by
    intro h0 h1
    obtain ⟨x, hx⟩ := (label_zero a).mp h0
    obtain ⟨y, hy⟩ := (label_one a).mp h1
    have hny : y ≠ 0 := by intro h; rw [h] at hy; simp [ha.symm] at hy
    exact hn (x / y) (by rw [div_pow, hx, ← hy, mul_div_cancel_right₀ _ (pow_ne_zero _ hny)])
  rcases label_cases e with rfl | rfl <;> rcases label_cases f with rfl | rfl
  · rfl
  · exact (bad he hf).elim
  · exact (bad hf he).elim
  · rfl

theorem label_mul {K : Type*} [Field K] {a b : K} {e f : ZMod 2}
    (ha : Label a e) (hb : Label b f) : Label (a * b) (e + f) := by
  rcases label_cases e with rfl | rfl <;> rcases label_cases f with rfl | rfl
  · rw [zero_add, label_zero]
    obtain ⟨x, rfl⟩ := (label_zero a).mp ha
    obtain ⟨y, rfl⟩ := (label_zero b).mp hb
    exact ⟨x * y, by ring⟩
  · rw [zero_add, label_one]
    obtain ⟨x, rfl⟩ := (label_zero a).mp ha
    obtain ⟨y, rfl⟩ := (label_one b).mp hb
    exact ⟨x * y, by ring⟩
  · rw [add_zero, label_one]
    obtain ⟨x, rfl⟩ := (label_one a).mp ha
    obtain ⟨y, rfl⟩ := (label_zero b).mp hb
    exact ⟨x * y, by ring⟩
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, label_zero]
    obtain ⟨x, rfl⟩ := (label_one a).mp ha
    obtain ⟨y, rfl⟩ := (label_one b).mp hb
    exact ⟨2 * x * y, by ring⟩

theorem rational_labels (hf : FrobeniusRootTest) {a : ℚ} (ha : a ≠ 0) :
    LocalPowers {2} 8 a ↔ ∃! e, Label a e := by
  rw [exact_exception hf _ ha]
  constructor
  · rintro (h | ⟨_, h⟩)
    · have hz := (label_zero a).mpr h
      exact ⟨0, hz, fun _ h' => label_unique rational_failure ha h' hz⟩
    have hz := (label_one a).mpr h
    exact ⟨1, hz, fun _ h' => label_unique rational_failure ha h' hz⟩
  · rintro ⟨e, he, _⟩
    rcases label_cases e with rfl | rfl
    · exact Or.inl ((label_zero a).mp he)
    exact Or.inr ⟨by simp, (label_one a).mp he⟩

def Everywhere (a : RealQuadratic) : Prop :=
  (∀ w : HeightOneSpectrum (𝓞 RealQuadratic), ∃ x : w.adicCompletion RealQuadratic,
      x ^ 8 = FinitePlace.embedding w a) ∧
  (∀ v : InfinitePlace RealQuadratic, ∃ x : v.Completion,
      x ^ 8 = algebraMap RealQuadratic v.Completion a)

def QuadraticRootTest : Prop :=
  ∀ a : RealQuadratic, a ≠ 0 → Everywhere a →
    ∃ F : IntermediateField RealQuadratic (AlgebraicClosure RealQuadratic),
      FiniteDimensional RealQuadratic F ∧ IsGalois RealQuadratic F ∧
      (∃ t : F, t ^ 2 = 2) ∧ (∃ c : F ≃ₐ[RealQuadratic] F, Inverts c 8) ∧
      RootCover RealQuadratic F 8 a

theorem label_local {E : Type*} [Field E] (f : RealQuadratic →+* E)
    (h : ∃ x : E, x ^ 8 = 16) {a : RealQuadratic} {e : ZMod 2} (he : Label a e) :
    ∃ x : E, x ^ 8 = f a := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, rfl⟩ := he
  exact ⟨x ^ e.val * f y, by
    rw [mul_pow, pow_right_comm, hx, map_mul, map_pow, map_ofNat, map_pow]⟩

theorem quadratic_labels (hf : QuadraticRootTest) {a : RealQuadratic} (ha : a ≠ 0) :
    Everywhere a ↔ ∃! e, Label a e := by
  constructor
  · intro h
    obtain ⟨F, hfin, hgal, ⟨t, ht⟩, ⟨c, hc⟩, hcov⟩ := hf a ha h
    rcases eighth_classes ht ha hcov hc with h' | h'
    · have hz := (label_zero a).mpr h'
      exact ⟨0, hz, fun _ hv => label_unique quadratic_failure ha hv hz⟩
    have hz := (label_one a).mpr h'
    exact ⟨1, hz, fun _ hv => label_unique quadratic_failure ha hv hz⟩
  · rintro ⟨e, he, _⟩
    exact ⟨fun w => label_local (FinitePlace.embedding w) (finite_completion w) he,
      fun v => label_local _ (archimedean_completion v) he⟩

end GaloisEmbeddingAndMassey.Wang

