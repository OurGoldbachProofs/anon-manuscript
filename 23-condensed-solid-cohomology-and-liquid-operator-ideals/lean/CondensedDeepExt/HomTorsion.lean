import CondensedDeepExt.HomRationalTarget

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

section General
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] {S : ShortComplex C} {M : C}

lemma zero_degree {X Y : C} (h : Subsingleton (X ⟶ Y)) :
    Subsingleton (Ext.{0} X Y 0) :=
  ⟨fun _ _ => Ext.addEquiv₀.injective (h.elim _ _)⟩

lemma vanish_source_middle (hs : S.ShortExact) {n : ℕ} (hf : Subsingleton (Ext.{0} S.X₁ M n))
    (hg : Subsingleton (Ext.{0} S.X₃ M n)) : Subsingleton (Ext.{0} S.X₂ M n) := by
  have hz (x : Ext.{0} S.X₂ M n) : x = 0 := by
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₂ hs M x (hf.elim _ _)
    rw [← hu, hg.elim u 0, Ext.comp_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma vanish_target_middle (hs : S.ShortExact) {n : ℕ} (hf : Subsingleton (Ext.{0} M S.X₁ n))
    (hg : Subsingleton (Ext.{0} M S.X₃ n)) : Subsingleton (Ext.{0} M S.X₂ n) := by
  have hz (x : Ext.{0} M S.X₂ n) : x = 0 := by
    obtain ⟨u,hu⟩ := Ext.covariant_sequence_exact₂ M hs x (hg.elim _ _)
    rw [← hu, hf.elim u 0, Ext.zero_comp]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

def projectExt (hs : S.ShortExact) (h : ∀ n, Subsingleton (Ext.{0} M S.X₁ n))
    (n : ℕ) : Ext.{0} M S.X₂ n ≃+ Ext.{0} M S.X₃ n := by
  refine AddEquiv.ofBijective ((Ext.mk₀ S.g).postcomp M (add_zero n)) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,hu⟩ := Ext.covariant_sequence_exact₂ M hs x hx
    rw [← hu,(h n).elim u 0,Ext.zero_comp]
  · intro x
    exact Ext.covariant_sequence_exact₃ M hs x (show n+1 = n+1 from rfl) ((h _).elim _ _)

def leftConnectExt (hs : S.ShortExact) (h : ∀ n, Subsingleton (Ext.{0} S.X₂ M n))
    (n : ℕ) : Ext.{0} S.X₁ M n ≃+ Ext.{0} S.X₃ M (n+1) := by
  have eq : 1+n = n+1 := Nat.add_comm _ _
  refine AddEquiv.ofBijective (hs.extClass.precomp M eq) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₁ hs M x eq hx
    rw [← hu,(h n).elim u 0,Ext.comp_zero]
  · intro x
    exact Ext.contravariant_sequence_exact₃ hs M x ((h _).elim _ _) eq

end General

lemma profinite_rational_hom : Subsingleton (ProfiniteIntegers ⟶ disc ℚ) := by
  have hz (f : ProfiniteIntegers ⟶ disc ℚ) : f = 0 := by
    let u := cokernel.π (radix factorialBase) ≫ f
    let x := coeff ℚ u
    have he (n : ℕ) : x (n+1) = factorialBase n • x n := by
      apply sub_eq_zero.mp
      change coeff ℚ u (n+1) - factorialBase n • coeff ℚ u n = _
      rw [← transpose_radix]
      unfold u
      rw [← Category.assoc, cokernel.condition, zero_comp, map_zero]
      rfl
    apply (cancel_epi (cokernel.π (radix factorialBase))).mp
    rw [comp_zero]
    apply coeff_injective
    rw [map_zero]
    apply Finsupp.ext
    intro i
    change x i = 0
    by_contra h
    have hne (k : ℕ) : x (i+k) ≠ 0 := by
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [← Nat.add_assoc,he,nsmul_eq_mul]
        exact mul_ne_zero (by exact_mod_cast factorial_ne _) ih
    let N := x.support.sup id
    have hle : i+(N+1) ≤ N :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr (hne (N+1)))
    omega
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

lemma torsion_tensor_zero (x : ℚ ⊗[ℤ] RatModInt) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    have he : (s.den : ℤ) • (r / s.den) = r := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ (by exact_mod_cast s.den_ne_zero)]
    have hs : (s.den : ℤ) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) s) = 0 := by
      rw [← map_zsmul, zsmul_eq_mul, Int.cast_natCast, Rat.den_mul_eq_num]
      change ((↑(s.num : ℚ) : RatModInt)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨s.num, by rw [zsmul_eq_mul,mul_one]⟩
    rw [← he, TensorProduct.smul_tmul, hs, TensorProduct.tmul_zero]
  | add x y ih ij => rw [ih, ij, add_zero]

theorem profinite_rational_ext (n : ℕ) :
    Subsingleton (Ext.{0} ProfiniteIntegers (disc ℚ) n) := by
  match n with
  | 0 => exact zero_degree profinite_rational_hom
  | 1 =>
    let e := (ext_profinite_discrete ℚ).trans (TensorProduct.comm ℤ RatModInt ℚ).toAddEquiv
    exact ⟨fun x y => e.injective ((torsion_tensor_zero _).trans (torsion_tensor_zero _).symm)⟩
  | m+2 => exact presented_ext_high (radix_mono factorial_lower) (disc_solid ℚ) m

theorem quotient_torsion_ext (n : ℕ) :
    Subsingleton (Ext.{0} AdelicQuotient (disc RatModInt) n) := by
  match n with
  | 0 => exact zero_degree (hom_circle_zero _ _)
  | 1 =>
    let e := ext_adelic_quotient_discrete RatModInt
    exact ⟨fun x y => e.injective ((torsion_tensor_zero _).trans (torsion_tensor_zero _).symm)⟩
  | m+2 => exact presented_ext_high (tower_mono factorial_lower) (disc_solid _) m

def quotientRational : Ext.{0} AdelicQuotient (disc ℚ) 1 ≃+ ℚ :=
  ((((leftConnectExt (diagonal_sequence factorial_lower) profinite_rational_ext 0).symm.trans
     Ext.addEquiv₀).trans (pointHom _))).trans (pointDiscrete ℚ)

end CondensedDeepExt
