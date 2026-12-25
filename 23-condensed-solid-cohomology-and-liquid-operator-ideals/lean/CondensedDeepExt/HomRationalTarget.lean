import CondensedDeepExt.HomCompleteTarget

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {M : LightCondAb}

def rationalStage (n : ℕ) : disc ℤ ⟶ disc ℚ :=
  summand n ≫ rationalSequence.g

lemma rational_stage_step (n : ℕ) :
    rationalStage n = factorialBase n • rationalStage (n+1) := by
  apply sub_eq_zero.mp
  unfold rationalStage
  rw [← Preadditive.nsmul_comp, ← Preadditive.sub_comp, ← summand_relation,
    Category.assoc, rationalSequence.zero, comp_zero]

lemma rational_stage_ext {f g : disc ℚ ⟶ M}
    (h : ∀ n, rationalStage n ≫ f = rationalStage n ≫ g) : f = g := by
  have := rational_sequence.epi_g
  apply (cancel_epi rationalSequence.g).mp
  apply (sumHom M).injective
  funext n
  rw [sumHom_apply, sumHom_apply, ← Category.assoc, ← Category.assoc]
  exact h n

/-- The colimit property for the chain with successive multipliers 2,3,... . -/
theorem rational_colimit (x : ℕ → (disc ℤ ⟶ M))
    (hx : ∀ n, x n = factorialBase n • x (n+1)) :
    ∃! f : disc ℚ ⟶ M, ∀ n, rationalStage n ≫ f = x n := by
  obtain ⟨g,hg⟩ := (sumHom M).surjective x
  have he : rationalSequence.f ≫ g = 0 := by
    apply (sumHom M).injective
    funext n
    rw [sumHom_apply, ← Category.assoc, summand_relation, Preadditive.sub_comp,
      Preadditive.nsmul_comp, ← sumHom_apply, ← sumHom_apply, hg, hx n, sub_self, map_zero]
    rfl
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₂ rational_sequence M (Ext.mk₀ g)
    (by rw [Ext.mk₀_comp_mk₀,he, Ext.mk₀_zero])
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  rw [Ext.mk₀_comp_mk₀] at hu
  have hf (n) : rationalStage n ≫ f = x n := by
    rw [rationalStage, Category.assoc, (Ext.mk₀_bijective _ _).injective hu, ← sumHom_apply, hg]
  exact ⟨f,hf,fun k hk => rational_stage_ext fun i => (hk i).trans (hf i).symm⟩

def Scalable (M : LightCondAb) : Prop :=
  ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun x : Fr Point ⟶ M => n • x)

lemma scaled_unit (h : Scalable M) (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (fun x : disc ℤ ⟶ M => n • x) := by
  let e := pointSections M
  constructor
  · intro x y he
    apply e.injective
    apply (h n hn).injective
    exact (map_nsmul e n x).symm.trans ((congrArg e he).trans (map_nsmul e n y))
  · intro x
    obtain ⟨u,hu⟩ := (h n hn).surjective (e x)
    refine ⟨e.symm u, e.injective ?_⟩
    change e (n • e.symm u) = _
    rw [map_nsmul, e.apply_symm_apply]
    exact hu

lemma factorial_ne (i : ℕ) : factorialBase i ≠ 0 := Nat.succ_ne_zero _

def rationalEvaluation (h : Scalable M) : (disc ℚ ⟶ M) ≃+ (disc ℤ ⟶ M) := by
  let f : (disc ℚ ⟶ M) →+ (disc ℤ ⟶ M) := AddMonoidHom.mk' (fun g => rationalStage 0 ≫ g)
    (by intro x y; rw [Preadditive.comp_add])
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    apply rational_stage_ext
    intro i
    induction i with
    | zero => exact he
    | succ i ih =>
      rw [rational_stage_step i,Preadditive.nsmul_comp,Preadditive.nsmul_comp] at ih
      exact (scaled_unit h _ (factorial_ne i)).injective ih
  · intro x
    choose lift hl using fun i => (scaled_unit h _ (factorial_ne i)).surjective
    let y := Nat.rec (motive := fun _ => disc ℤ ⟶ M) x lift
    obtain ⟨g,hg,_⟩ := rational_colimit y (fun n => (hl n (y n)).symm)
    exact ⟨g,hg 0⟩

def rationalHom (h : Scalable M) : (disc ℚ ⟶ M) ≃+ (Fr Point ⟶ M) :=
  (rationalEvaluation h).trans (pointSections M)

theorem rationalExt (h : Scalable M) (n : ℕ) :
    Subsingleton (Ext.{0} (disc ℚ) M (n+1)) := by
  cases n with
  | succ n => exact rational_high _ n
  | zero =>
    apply rational_ext_zero
    intro x
    choose lift hl using fun i => (h _ (factorial_ne i)).surjective
    let y := Nat.rec (motive := fun _ => Fr Point ⟶ M) 0 (fun i v => lift i (v - x i))
    refine ⟨y, fun i => ?_⟩
    have he : factorialBase i • y (i+1) = y i - x i := hl _ _
    rw [he, sub_sub_cancel]

theorem rational_scalable : Scalable (disc ℚ) := by
  intro n hn
  let e := pointDiscrete ℚ
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  constructor
  · intro x y he
    have hu : e (n • x) = e (n • y) := congrArg e he
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at hu
    exact e.injective (mul_left_cancel₀ h hu)
  · intro x
    refine ⟨e.symm (e x / n), e.injective ?_⟩
    change e (n • _) = _
    rw [map_nsmul,e.apply_symm_apply,nsmul_eq_mul,mul_div_cancel₀ _ h]

theorem quotient_scalable : Scalable AdelicQuotient := by
  intro n hn
  let u := quotientEndRing (1 / n)
  have he : n • u.asHom = 𝟙 _ := by
    have h : n • u = (1 : End AdelicQuotient) := by
      unfold u
      rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn), map_one]
    exact (map_nsmul End.addEquiv n u).symm.trans (congrArg End.addEquiv h)
  have hs (x : Fr Point ⟶ AdelicQuotient) : n • (x ≫ u.asHom) = x := by
    rw [← Preadditive.comp_nsmul, he, Category.comp_id]
  refine ⟨?_, fun x => ⟨x ≫ u.asHom, hs x⟩⟩
  intro x y h
  have hu := congrArg (fun z => z ≫ u.asHom) h
  simpa only [Preadditive.nsmul_comp,hs] using hu

end CondensedDeepExt
