import CondensedDeepExt.CrtLocal
import CondensedDeepExt.CrtLocalEquiv
import CondensedDeepExt.HomPrimaryExt

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt

variable {p q : ℕ} {M : LightCondAb}

lemma primary_divisible (hp : 2 ≤ p) :
    Function.Surjective (fun x : Primary p => p • x) := by
  intro a
  obtain ⟨y,rfl⟩ := locReduce_onto p a
  obtain ⟨x,hx⟩ := (loc_mul hp).surjective y
  exact ⟨locReduce p x, (map_nsmul (locReduce p) p x).symm.trans (congrArg (locReduce p) hx)⟩

lemma point_scalar_of_iso (h : IsIso (p • 𝟙 M)) :
    Function.Bijective (fun x : Points M => p • x) := by
  have he (x : Points M) : x ≫ (p • 𝟙 M) = p • x := by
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

lemma ext_scalar_of_iso (h : IsIso (p • 𝟙 M)) (N : LightCondAb) (n : ℕ) :
    Function.Bijective (fun x : Ext.{0} M N n => p • x) := by
  let e := extSourceIso N (asIso (p • 𝟙 M)).symm n
  have he : (fun x : Ext.{0} M N n => p • x) = e := by
    funext x
    change p • x = (Ext.mk₀ (p • 𝟙 M)).comp x (zero_add n)
    have a : Ext.mk₀ (p • 𝟙 M) = p • Ext.mk₀ (𝟙 M) := map_nsmul Ext.addEquiv₀.symm p (𝟙 M)
    rw [a]
    exact ((congrArg (p • ·) (Ext.mk₀_id_comp x).symm).trans
      (map_nsmul (x.postcomp M (zero_add n)) p (Ext.mk₀ (𝟙 M))).symm)
  rw [he]
  exact e.bijective

lemma primary_hom_zero (hp : 2 ≤ p) (h : Function.Injective (fun x : Points M => p • x)) :
    Subsingleton (disc (Primary p) ⟶ M) := by
  have hg := (primary_sequence hp).epi_g
  have hz (f : disc (Primary p) ⟶ M) : f = 0 := by
    let g := (primarySequence hp).g ≫ f
    have he : (primarySequence hp).f ≫ g = 0 := by
      unfold g
      rw [← Category.assoc,ShortComplex.zero, zero_comp]
    apply (cancel_epi (primarySequence hp).g).mp
    rw [comp_zero]
    apply (telescopeCoordinates M).injective
    rw [map_zero]
    funext i
    change telescopeCoordinates M g i = 0
    induction i with
    | zero =>
      have h₀ := primary_delta_zero hp g
      rw [he, map_zero, Pi.zero_apply] at h₀
      exact h ((sub_eq_zero.mp h₀.symm).symm.trans (smul_zero p).symm)
    | succ i ih =>
      have h₁ := primary_delta_step hp g i
      rw [he, map_zero, Pi.zero_apply, ih] at h₁
      exact h ((sub_eq_zero.mp h₁.symm).symm.trans (smul_zero p).symm)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma primary_ext_zero (hp : 2 ≤ p) (h : Function.Surjective (fun x : Points M => p • x)) :
    Subsingleton (Ext.{0} (disc (Primary p)) M 1) := by
  choose lift hl using h
  have hz (u : Ext.{0} (disc (Primary p)) M 1) : u = 0 := by
    obtain ⟨f,rfl⟩ := primary_onto hp M u
    apply (primary_ker _ _).mpr
    let x := telescopeCoordinates M f
    let y := Nat.rec (motive := fun _ => Points M) (lift (0 - x 0))
      (fun n v => lift (v - x (n+1)))
    obtain ⟨g,hg⟩ := (telescopeCoordinates M).surjective y
    refine ⟨g,(telescopeCoordinates M).injective ?_⟩
    funext i
    cases i with
    | zero =>
      have he : p • y 0 = 0 - x 0 := hl _
      rw [primary_delta_zero,hg,he,sub_sub_cancel]
    | succ i =>
      have he : p • y (i+1) = y i - x (i+1) := hl _
      rw [primary_delta_step,hg,he,sub_sub_cancel]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem primary_null (hp : 2 ≤ p) (h : IsIso (p • 𝟙 M)) : NullExt (disc (Primary p)) M := by
  intro n
  match n with
  | 0 => exact zero_degree (primary_hom_zero hp (point_scalar_of_iso h).injective)
  | 1 => exact primary_ext_zero hp (point_scalar_of_iso h).surjective
  | n+2 => exact primary_high hp M n

end CondensedDeepExt
