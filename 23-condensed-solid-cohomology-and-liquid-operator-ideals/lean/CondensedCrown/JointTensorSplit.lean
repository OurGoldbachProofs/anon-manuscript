import CondensedZenith.DirectExponent

/-! Splitting the source into a prescribed kernel and a complement. -/

noncomputable section
open Module Finset CondensedDeep
open CondensedAnalytic.OperatorIdeals.C3 CondensedApex.Projection
open scoped Classical
namespace CondensedCrown.Joint

variable {q : ℕ} [Fact q.Prime] {U X : Type} [AddCommGroup U] [AddCommGroup X]
    [Module (ZMod q) U] [Module (ZMod q) X]

theorem split_kernel {V W : Submodule (ZMod q) U} (hw : IsCompl V W)
    (A B : U →ₗ[ZMod q] X) :
    (A-B).ker = V ↔
      A.domRestrict V = B.domRestrict V ∧
      Function.Injective (A.domRestrict W - B.domRestrict W) := by
  have hz (x : U) : x ∈ (A-B).ker ↔ A x = B x := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  constructor
  · intro he
    constructor
    · apply LinearMap.ext
      intro x
      exact (hz x).mp (he.symm ▸ x.property)
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro x hx
    have hx' : x.val ∈ (A-B).ker := hx
    rw [he] at hx'
    have h : x.val ∈ V ⊓ W := ⟨hx',x.property⟩
    rw [hw.inf_eq_bot,Submodule.mem_bot] at h
    exact (Submodule.mem_bot _).mpr (Subtype.ext h)
  rintro ⟨he,hi⟩
  have hv : V ≤ (A-B).ker := fun x hx => (hz x).mpr
    (congrArg (fun f : V →ₗ[ZMod q] X => f ⟨x,hx⟩) he)
  refine le_antisymm ?_ hv
  intro x hx
  have hall : x ∈ V ⊔ W := by rw [hw.sup_eq_top]; trivial
  obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hall
  have h : z ∈ (A-B).ker := by
    simpa only [add_sub_cancel_left] using (A-B).ker.sub_mem hx (hv hy)
  have hzero : (⟨z,hz'⟩ : W) = 0 := hi (by rw [map_zero]; exact h)
  have e : z = 0 := congrArg Subtype.val hzero
  simpa only [e,add_zero] using hy

theorem split_indicator [Fintype U] {V W : Submodule (ZMod q) U} (hw : IsCompl V W)
    (A B : U →ₗ[ZMod q] X) :
    (if (A-B).ker = V then (1:ℝ) else 0) =
      eye (A.domRestrict V) (B.domRestrict V) * full (A.domRestrict W - B.domRestrict W) := by
  simp only [split_kernel hw,eye,full]
  split_ifs <;> simp_all

end CondensedCrown.Joint
