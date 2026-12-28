module
public import QuarticDelPezzoTwoGroupClosure.QdtSwitch
public import QuarticDelPezzoTwoGroupClosure.QdtClassification

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {H V T : Type} [AddCommGroup H] [Module Bit H] [AddCommGroup V]
    [Module Bit V] [AddCommGroup T] [Module Bit T]

/-- When the local width is minimal, switching all independent
marking coordinates eliminates the entire detected image. -/
theorem full_cut (S R : Submodule Bit H) [FiniteDimensional Bit S]
    [FiniteDimensional Bit R] (f : H →ₗ[Bit] V)
    (keep : S ⊓ f.ker ≤ R) (t a b : ℕ)
    (compare : Module.finrank Bit S + b = Module.finrank Bit R + a)
    (width : a+b ≤ 2*t + Module.finrank Bit (S.map f))
    (lower : t + Module.finrank Bit (S.map f) ≤ a)
    (inertia : t ≤ b) :
    R = S ⊓ f.ker ∧ a = t + Module.finrank Bit (S.map f) ∧ b = t := by
  have dim := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict] at dim
  have k : (f.domRestrict S).ker.map S.subtype = S ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,h,rfl⟩
  have d := LinearMap.finrank_range_of_inj (f := S.subtype.domRestrict (f.domRestrict S).ker)
    (fun _ _ h => Subtype.ext (S.subtype_injective h))
  rw [LinearMap.range_domRestrict,k] at d
  exact ⟨(Submodule.eq_of_le_of_finrank_eq keep (by omega)).symm, by omega, by omega⟩

/-- At two mutually inverse split places, the old localization is
diagonal. Reciprocity and a nonsingular boundary matrix identify
the two inertia values whenever they come from rational torsion. -/
theorem twin_equal (incl : T →ₗ[Bit] V) (p : V →ₗ[Bit] T)
    (cois : p.ker ≤ incl.range) (test : V →ₗ[Bit] T)
    (dual : Function.Injective (test.comp incl))
    (u v : V) (hu : p u = 0) (hv : p v = 0) (recip : test u = test v) :
    ∃ t, u = incl t ∧ v = incl t := by
  obtain ⟨a,ha⟩ := cois (LinearMap.mem_ker.mpr hu)
  obtain ⟨b,hb⟩ := cois (LinearMap.mem_ker.mpr hv)
  have e : a = b := dual (by simpa only [LinearMap.comp_apply,ha,hb] using
    (show test (incl a) = test (incl b) by rw [ha,hb,recip]))
  exact ⟨a,ha.symm,by rw [e,hb]⟩

/-- Cancel the common inertia by the new boundary, then use the old
marking coordinates to rule out a nonzero correction. -/
theorem twin_cancel (S R : Submodule Bit H) (M : H →ₗ[Bit] T)
    (old new : T →ₗ[Bit] H) (f i j : H →ₗ[Bit] V)
    (incl : T →ₗ[Bit] V) (p : V →ₗ[Bit] T)
    (om : ∀ t, old t ∈ S) (nm : ∀ t, new t ∈ R)
    (mo : ∀ t, M (old t) = t) (mn : ∀ t, M (new t) = t)
    (ni : ∀ t, i (new t) = incl t) (nj : ∀ t, j (new t) = incl t)
    (common : ∀ x ∈ R, i x = 0 → j x = 0 → x ∈ S ∧ f x = 0)
    (invisible : ∀ x ∈ S, M x = 0 → p (f x) = 0)
    (nonsing : Function.Injective ((p.comp f).comp old))
    (x : H) (hx : x ∈ R) (mx : M x = 0)
    (same : ∃ t, i x = incl t ∧ j x = incl t) :
    x ∈ S ∧ f x = 0 := by
  obtain ⟨t,a,b⟩ := same
  have y := common (x - new t) (R.sub_mem hx (nm t))
    (by rw [map_sub,ni,a,sub_self]) (by rw [map_sub,nj,b,sub_self])
  have u := invisible (x - new t + old t) (S.add_mem y.1 (om t))
    (by rw [map_add,map_sub,mo,mn,mx,zero_sub,neg_add_cancel])
  rw [map_add,y.2,zero_add] at u
  have eq : t = 0 := nonsing (by rw [map_zero]; exact u)
  simpa only [eq,map_zero,sub_zero] using y

def shortMixed : List ℕ :=
  [22,28,30,34,36,49,52,56,57,58,64,67,70,71,82,84,87]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem marked_targets :
    shortMixed.length = 17 ∧
    selectStats (fun r => shortMixed.contains r.tag) = shortMixed ∧
    selectStats (fun r => shortMixed.contains r.tag && r.marked == 1) =
      [36,67,70,71,87] ∧
    selectStats (fun r => shortMixed.contains r.tag && r.marked == 3) = [28] := by
  decide

end Qdt
