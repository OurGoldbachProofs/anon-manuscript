import CondensedDeepExt.HomLocalInteger

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {p q : ℕ} {X M : LightCondAb}

lemma hom_scale_of_iso (X : LightCondAb) (h : IsIso (p • 𝟙 M)) :
    Function.Bijective (fun x : X ⟶ M => p • x) := by
  have he (x : X ⟶ M) : x ≫ (p • 𝟙 M) = p • x := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
  constructor
  · intro x y e
    apply (cancel_mono (p • 𝟙 M)).mp
    rw [he, he]
    exact e
  · intro x
    refine ⟨x ≫ inv (p • 𝟙 M), ?_⟩
    change p • (x ≫ _) = x
    rw [← he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

def adicLocalInclusion (hp : 2 ≤ p) :
    Points (Adic p) →+ (Adic p ⟶ LocalField p) :=
  AddMonoidHom.mk' (fun x => (adic_end hp).symm x ≫ localFromH p) (by
    intro x y; rw [map_add,Preadditive.add_comp])

lemma adic_local_inj (hp : 2 ≤ p) : Function.Injective (adicLocalInclusion hp) := by
  have : Mono (localFromH p) := (local_exact_h p).mono_f
  exact fun _ _ h => (adic_end hp).symm.injective ((cancel_mono (localFromH p)).mp h)

lemma adic_local_denominator (hp : 2 ≤ p) (f : Adic p ⟶ LocalField p) :
    ∃ i : ℕ, p^i • f ∈ (adicLocalInclusion hp).range := by
  let a := initial p _ (f ≫ localToD p)
  obtain ⟨i, hi⟩ := (initial_range a).mp ⟨_,rfl⟩
  have he : (p^i • f) ≫ localToD p = 0 := by
    apply initial_injective (p := p)
    rw [Preadditive.nsmul_comp, map_nsmul, map_zero]
    exact hi
  have := (local_exact_h p).mono_f
  let u := (local_exact_h p).exact.lift _ he
  refine ⟨i, adic_end hp u, ?_⟩
  change (adic_end hp).symm (adic_end hp u) ≫ localFromH p = _
  rw [AddEquiv.symm_apply_apply]
  exact (local_exact_h p).exact.lift_f _ he

def adicLocalHom (hp : 2 ≤ p) (ht : ∀ a : Primary p, ∃ i : ℕ, p^i • a = 0) :
    (Adic p ⟶ LocalField p) ≃+ Points (LocalField p) :=
  invertPrime p (adicLocalInclusion hp) (localPointInclusion p) (adic_local_inj hp)
    (local_point_inj p) (adic_local_denominator hp) (local_point_denominator p ht)
    (hom_scale_of_iso _ (local_mul_iso hp)) (point_scalar_of_iso (local_mul_iso hp))

lemma adic_primary_ext (hp : 2 ≤ p) (hd : Function.Surjective (fun a : Primary q => p • a))
    (n : ℕ) : Subsingleton (Ext.{0} (Adic p) (disc (Primary q)) (n+1)) := by
  cases n with
  | zero => exact ext_divisible hp hd
  | succ n => exact ext_adic_ge_two hp (disc_solid _) n

lemma adic_local_ext (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (Adic p) (LocalField p) (n+1)) :=
  vanish_target_middle (local_exact_h p) (adic_self_ext hp n)
    (adic_primary_ext hp (primary_divisible hp) n)

def localRestriction (hp : 2 ≤ p) (h : IsIso (p • 𝟙 M)) (n : ℕ) :
    Ext.{0} (LocalField p) M n ≃+ Ext.{0} (Adic p) M n :=
  restrictExt (local_exact_h p) (primary_null hp h) n

lemma local_cross_orthogonal (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : Function.Bijective (fun a : Primary q => p • a))
    (hi : IsIso (p • 𝟙 (LocalField q))) : NullExt (LocalField p) (LocalField q) := by
  intro n
  have h : Subsingleton (Ext.{0} (Adic p) (LocalField q) n) := by
    apply vanish_target_middle (local_exact_h q)
    · cases n with
      | zero => exact zero_degree (adic_cross hp hq hc).1
      | succ n => exact (adic_cross hp hq hc).2 n
    · cases n with
      | zero => exact zero_degree (hom_prime_to hd.injective)
      | succ n => exact adic_primary_ext hp hd.surjective n
  exact (localRestriction hp hi n).toEquiv.subsingleton

end CondensedDeepExt
