import CondensedDeepExt.HomLocalScalar

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {p : ℕ}

lemma primary_hom_integer (hp : 2 ≤ p) : Subsingleton (disc (Primary p) ⟶ disc ℤ) := by
  refine primary_hom_zero hp ?_
  intro x y he
  let e := pointDiscrete ℤ
  have hu : e (p • x) = e (p • y) := congrArg e he
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at hu
  exact e.injective (mul_left_cancel₀
    (show (p : ℤ) ≠ 0 by exact_mod_cast (show p ≠ 0 by omega)) hu)

theorem local_integer_hom (hp : 2 ≤ p) : Subsingleton (LocalField p ⟶ disc ℤ) := by
  have h : Subsingleton (Ext.{0} (LocalField p) (disc ℤ) 0) :=
    vanish_source_middle (local_exact_h p)
      (zero_degree (hom_completion_zero (w := fixedBase p) (fun _ => hp)))
      (zero_degree (primary_hom_integer hp))
  exact Ext.addEquiv₀.symm.toEquiv.subsingleton

theorem local_integer_high (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (LocalField p) (disc ℤ) (n+2)) :=
  vanish_source_middle (local_exact_h p)
    (ext_adic_ge_two hp (disc_solid ℤ) n) (primary_high hp _ n)

def localExtInclusion (hp : 2 ≤ p) :
    Points (Adic p) →+ Ext.{0} (LocalField p) (disc ℤ) 1 :=
  ((Ext.mk₀ (localToD p)).precomp (disc ℤ) (zero_add 1)).comp
    (primaryInteger hp).symm.toAddMonoidHom

def localPointInclusion (p : ℕ) : Points (Adic p) →+ Points (LocalField p) :=
  AddMonoidHom.mk' (fun x => x ≫ localFromH p) (by intro x y; rw [Preadditive.add_comp])

lemma local_ext_inj (hp : 2 ≤ p) : Function.Injective (localExtInclusion hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₃ (local_exact_h p) (disc ℤ)
    ((primaryInteger hp).symm x) hx (show 1 + 0 = 1 from rfl)
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).surjective u
  apply (primaryInteger hp).symm.injective
  rw [map_zero,← hu,(hom_completion_zero (w := fixedBase p) (fun _ => hp)).elim f 0,
    Ext.mk₀_zero, Ext.comp_zero]

lemma local_point_inj (p : ℕ) : Function.Injective (localPointInclusion p) := by
  have : Mono (localFromH p) := (local_exact_h p).mono_f
  exact fun _ _ hx => (cancel_mono (localFromH p)).mp hx

lemma local_ext_denominator (hp : 2 ≤ p) (ht : ∀ a : Primary p, ∃ i : ℕ, p^i • a = 0)
    (x : Ext.{0} (LocalField p) (disc ℤ) 1) :
    ∃ i : ℕ, p^i • x ∈ (localExtInclusion hp).range := by
  let g := (Ext.mk₀ (localFromH p)).precomp (disc ℤ) (zero_add 1)
  obtain ⟨i,hi⟩ := ht (ext_adic hp (g x))
  have hg : g (p^i • x) = 0 := by
    apply (ext_adic hp).injective
    rw [map_nsmul, map_nsmul, hi, map_zero]
  obtain ⟨u,hu⟩ := Ext.contravariant_sequence_exact₂ (local_exact_h p) (disc ℤ)
    (p^i • x) hg
  refine ⟨i,primaryInteger hp u, ?_⟩
  change (Ext.mk₀ (localToD p)).comp
    ((primaryInteger hp).symm (primaryInteger hp u)) (zero_add 1) = _
  rw [AddEquiv.symm_apply_apply]
  exact hu

lemma local_point_denominator (p : ℕ) (ht : ∀ a : Primary p, ∃ i : ℕ, p^i • a = 0)
    (x : Points (LocalField p)) : ∃ i : ℕ, p^i • x ∈ (localPointInclusion p).range := by
  obtain ⟨i,hi⟩ := ht (pointDiscrete _ (x ≫ localToD p))
  have he : (p^i • x) ≫ localToD p = 0 := by
    apply (pointDiscrete _).injective
    rw [Preadditive.nsmul_comp, map_nsmul, hi, map_zero]
  have := (local_exact_h p).mono_f
  exact ⟨i, _, (local_exact_h p).exact.lift_f _ he⟩

def localExtLocalization (hp : 2 ≤ p) (ht : ∀ a : Primary p, ∃ i : ℕ, p^i • a = 0) :
    Ext.{0} (LocalField p) (disc ℤ) 1 ≃+ Points (LocalField p) :=
  invertPrime p (localExtInclusion hp) (localPointInclusion p) (local_ext_inj hp)
    (local_point_inj p) (local_ext_denominator hp ht) (local_point_denominator p ht)
    (ext_scalar_of_iso (local_mul_iso hp) _ 1) (point_scalar_of_iso (local_mul_iso hp))

end CondensedDeepExt
