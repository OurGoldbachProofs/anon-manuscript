import CondensedDeep.Tower

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

variable {w : ℕ → ℕ} {d : ProdZ ⟶ ProdZ}

abbrev presentation (d : ProdZ ⟶ ProdZ) :=
  ShortComplex.mk d (cokernel.π d) (cokernel.condition d)

lemma presentation_exact (hd : Mono d) : (presentation d).ShortExact where
  exact := ShortComplex.exact_cokernel d

theorem presented_solid (hd : Mono d) : IsLightSolid (cokernel d) :=
  (isLightSolid_shortExact_two_of_three _ (presentation_exact hd)).2.1
    (power_solid ℕ) (power_solid ℕ)

theorem completion_solid (hw : ∀ i, 2 ≤ w i) : IsLightSolid (Completion w) :=
  presented_solid (radix_mono hw)

theorem circle_solid (hw : ∀ i, 2 ≤ w i) : IsLightSolid (Circle w) :=
  presented_solid (tower_mono hw)

theorem presented_ext_high (hd : Mono d) {M : LightCondAb} (hM : IsLightSolid M) (n : ℕ) :
    Subsingleton (Ext.{0} (cokernel d) M (n+2)) := by
  have hzero (x : Ext.{0} (cokernel d) M (n+2)) : x = 0 := by
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (presentation_exact hd) M x
      ((prod_ext hM (n+1)).elim _ _) (show 1 + (n+1) = n+2 by omega)
    rw [← hu, (prod_ext hM n).elim u 0, Ext.comp_zero]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

variable {A : Type} [AddCommGroup A]

def connecting (hd : Mono d) (A : Type) [AddCommGroup A] :
    (ProdZ ⟶ disc A) →+ Ext.{0} (cokernel d) (disc A) 1 :=
  ((presentation_exact hd).extClass.precomp (disc A) (show 1+0 = 1 from rfl)).comp
    Ext.addEquiv₀.symm.toAddMonoidHom

lemma connecting_onto (hd : Mono d) : Function.Surjective (connecting hd A) := by
  intro x
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (presentation_exact hd) (disc A) x
    ((prod_ext (disc_solid A) 0).elim _ _) (show 1 + 0 = 1 from rfl)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  exact ⟨f,hu⟩

lemma connecting_ker (hd : Mono d) (f : ProdZ ⟶ disc A) :
    connecting hd A f = 0 ↔ ∃ g, d ≫ g = f := by
  change (presentation_exact hd).extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ (presentation_exact hd) (disc A)
      (Ext.mk₀ f) (add_zero 1) h
    obtain ⟨g,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
    rw [Ext.mk₀_comp_mk₀] at hu
    exact ⟨g, (Ext.mk₀_bijective _ _).injective hu⟩
  · rintro ⟨g,rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact (presentation_exact hd).extClass_comp_assoc (Ext.mk₀ g)

def classes (hd : Mono d) (A : Type) [AddCommGroup A] :
    (ℕ →₀ A) →+ Ext.{0} (cokernel d) (disc A) 1 :=
  (connecting hd A).comp (hom_prodZ_discrete_equiv A).symm.toAddMonoidHom

lemma classes_onto (hd : Mono d) : Function.Surjective (classes hd A) :=
  (connecting_onto hd).comp (hom_prodZ_discrete_equiv A).symm.surjective

lemma classes_ker (hd : Mono d) (x : ℕ →₀ A) :
    classes hd A x = 0 ↔ ∃ g, coeff A (d ≫ g) = x := by
  change connecting hd A ((hom_prodZ_discrete_equiv A).symm x) = 0 ↔ _
  rw [connecting_ker]
  apply exists_congr
  intro g
  change d ≫ g = _ ↔ hom_prodZ_discrete_equiv A (d ≫ g) = x
  exact AddEquiv.eq_symm_apply _

theorem hom_circle_zero (w : ℕ → ℕ) (A : Type) [AddCommGroup A] :
    Subsingleton (Circle w ⟶ disc A) := by
  have h (f : Circle w ⟶ disc A) : f = 0 := by
    let u := cokernel.π (tower w) ≫ f
    have he : coeff A (tower w ≫ u) = 0 := by
      unfold u
      rw [← Category.assoc, cokernel.condition, zero_comp, map_zero]
    apply (cancel_epi (cokernel.π (tower w))).mp
    rw [comp_zero]
    apply coeff_injective
    rw [map_zero]
    apply Finsupp.ext
    intro n
    change coeff A u n = 0
    induction n with
    | zero => rw [← transpose_zero w, he]; rfl
    | succ n ih =>
      have hn := transpose_succ w u n
      rw [he, ih, smul_zero, sub_zero] at hn
      exact hn.symm
  exact ⟨fun f g => (h f).trans (h g).symm⟩

theorem hom_completion_zero (hw : ∀ i, 2 ≤ w i) :
    Subsingleton (Completion w ⟶ disc ℤ) := by
  have h (f : Completion w ⟶ disc ℤ) : f = 0 := by
    let u := cokernel.π (radix w) ≫ f
    have he : coeff ℤ (radix w ≫ u) = 0 := by
      unfold u
      rw [← Category.assoc, cokernel.condition, zero_comp, map_zero]
    have step (n : ℕ) : coeff ℤ u (n+1) = w n • coeff ℤ u n := by
      apply sub_eq_zero.mp
      rw [← transpose_radix, he]; rfl
    apply (cancel_epi (cokernel.π (radix w))).mp
    rw [comp_zero]
    apply coeff_injective
    rw [map_zero]
    apply Finsupp.ext
    intro n
    change coeff ℤ u n = 0
    by_contra hne
    have hn (k : ℕ) : coeff ℤ u (n+k) ≠ 0 := by
      induction k with
      | zero => exact hne
      | succ k ih =>
        rw [← Nat.add_assoc, step, nsmul_eq_mul]
        exact mul_ne_zero (by exact_mod_cast (show w (n+k) ≠ 0 by have := hw (n+k); omega)) ih
    let s := (coeff ℤ u).support
    have hl := Finset.le_sup (s := s) (f := id)
      (Finsupp.mem_support_iff.mpr (hn (s.sup id+1)))
    change n + (s.sup id + 1) ≤ s.sup id at hl
    omega
  exact ⟨fun f g => (h f).trans (h g).symm⟩

end CondensedDeep
