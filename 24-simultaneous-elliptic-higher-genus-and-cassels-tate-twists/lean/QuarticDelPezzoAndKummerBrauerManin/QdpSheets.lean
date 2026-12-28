module
public import QuarticDelPezzoAndKummerBrauerManin.QdpCompression
public import QuarticDelPezzoAndKummerBrauerManin.QdpOrbits
public import QuarticDelPezzoAndKummerBrauerManin.QdpClassRepair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G V : Type} [Group G] [AddCommGroup V] [Module Bit V]
    (A : Action G) (f : G → V) (hf : ∀ g h, f (g*h) = f g + f h)

/-- An element fixing at least one of the ten geometric sheets. -/
def Sheet (g : G) := ∃ i, A.p g i = i ∧ A.s g i = 1

noncomputable def markOrbit (t i : Slot) : Bit := if base A i = t then 1 else 0

theorem odd_orbit : ∃ t, ∑ i, markOrbit A t i = 1 := by
  by_contra! h
  have hz (t) : ∑ i, markOrbit A t i = 0 :=
    (show ∀ b : Bit, b ≠ 1 → b = 0 by decide) _ (h t)
  have he : ∑ i, ∑ t, markOrbit A t i = 0 := by rw [Finset.sum_comm]; simp [hz]
  simp only [markOrbit,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at he
  rw [Fin.sum_univ_five] at he
  exact (by decide : (1:Bit)+1+1+1+1 ≠ 0) he

theorem twice_zero (v : V) : v + v = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun a : Bit => a • v) (show (1 : Bit) + 1 = 0 by decide)

include hf

omit [Module Bit V] in
theorem neutral_image : f 1 = 0 := by
  have e := hf 1 1
  rw [one_mul] at e
  exact (add_left_cancel (e.symm.trans (add_zero (f 1)).symm))

omit [Module Bit V] in
theorem collect_fixed (t : Slot) {I : Type} (w : I → V) (S : Finset I)
    (hw : ∀ i, ∃ g, A.p g t = t ∧ f g = w i) :
    ∃ g, A.p g t = t ∧ f g = ∑ i ∈ S, w i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,A.perm_one t, by rw [Finset.sum_empty,neutral_image f hf]⟩
  | @insert x S hx ih =>
    obtain ⟨g,hg,eg⟩ := hw x
    obtain ⟨h,hh,eh⟩ := ih
    exact ⟨g*h, by rw [A.perm,hh,hg], by rw [hf,eg,eh,Finset.sum_insert hx]⟩

/-- Transfer along an odd orbit without assuming transitivity or a rational root. -/
theorem fixed_image (t : Slot) (ht : ∑ i, markOrbit A t i = 1) (g : G) :
    ∃ h, A.p h t = t ∧ f h = f g := by
  let x (i : Slot) := markOrbit A t i • f (path A i)
  let w (i : Slot) := markOrbit A t i • f g + x i - x (A.p g i)
  have hw (i) : ∃ h, A.p h t = t ∧ f h = w i := by
    have eq : markOrbit A t (A.p g i) = markOrbit A t i := by
      simp only [markOrbit,base_fixed]
    by_cases e : base A i = t
    · have k : markOrbit A t i = 1 := by simp [markOrbit,e]
      refine ⟨(path A (A.p g i))⁻¹ * (g * path A i),?_,?_⟩
      · rw [← e,A.perm,A.perm,path_spec]
        have a := A.undo (path A (A.p g i)) (base A (A.p g i))
        rw [path_spec,base_fixed] at a
        exact a
      · simp only [w,x,eq,k,one_smul]
        rw [eq_sub_iff_add_eq,add_comm,← hf,mul_inv_cancel_left,hf]
    · have k : markOrbit A t i = 0 := by simp [markOrbit,e]
      exact ⟨1,A.perm_one t,by simp [neutral_image f hf,w,x,eq,k]⟩
  obtain ⟨h,hh,eh⟩ := collect_fixed A f hf t w Finset.univ hw
  refine ⟨h,hh,eh.trans ?_⟩
  simp only [w,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_smul,ht,
    one_smul,Equiv.sum_comp,add_sub_cancel_right]

/-- The sums of any number of allowed images already occur as sums of two.
Extra simultaneous quadratic characters may be included in f. -/
theorem sheet_pair {I : Type} (u : I → G) (hu : ∀ i, Sheet A (u i)) (S : Finset I) :
    ∃ g h, Sheet A g ∧ Sheet A h ∧ f g + f h = ∑ i ∈ S, f (u i) := by
  obtain ⟨t,ht⟩ := odd_orbit A
  have r := fixed_image A f hf t ht
  have one : Sheet A 1 := ⟨t,A.perm_one t,A.sign_one t⟩
  by_cases c : ∃ i k, A.p k t = t ∧ A.s k t = -1 ∧ f k = f (u i)
  · obtain ⟨i,k,hk,sk,ek⟩ := c
    obtain ⟨a,ha,ea⟩ := collect_fixed A f hf t _ S (fun j => r (u j))
    rcases A.unit a t with sa|sa
    · exact ⟨1,a,one,⟨t,ha,sa⟩,by rw [neutral_image f hf,zero_add,ea]⟩
    · refine ⟨u i,k*a,hu i,⟨t,by rw [A.perm,ha,hk],by rw [A.twist,ha,sk,sa]; decide⟩,?_⟩
      rw [hf,ek,← add_assoc,twice_zero,zero_add,ea]
  · have lift (i) : ∃ k, A.p k t = t ∧ A.s k t = 1 ∧ f k = f (u i) := by
      obtain ⟨k,hk,ek⟩ := r (u i)
      exact ⟨k,hk,(A.unit k t).resolve_right (fun sk => c ⟨i,k,hk,sk,ek⟩),ek⟩
    suffices ∃ k, A.p k t = t ∧ A.s k t = 1 ∧ f k = ∑ i ∈ S, f (u i) by
      obtain ⟨a,ha,sa,ea⟩ := this
      exact ⟨1,a,one,⟨t,ha,sa⟩,by rw [neutral_image f hf,zero_add,ea]⟩
    classical
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨1,A.perm_one t,A.sign_one t,by rw [Finset.sum_empty,neutral_image f hf]⟩
    | @insert i S hi ih =>
      obtain ⟨g,hg,sg,eg⟩ := lift i
      obtain ⟨h,hh,sh,eh⟩ := ih
      exact ⟨g*h,by rw [A.perm,hh,hg],by rw [A.twist,hh,sg,sh,one_mul],
        by rw [hf,eg,eh,Finset.sum_insert hi]⟩

theorem sheet_duality [Fintype G] [Module.Finite Bit V] (b : V) :
    (∀ l : Module.Dual Bit V, (∀ g, Sheet A g → l (f g) = 0) → l b = 0) ↔
      ∃ g h, Sheet A g ∧ Sheet A h ∧ f g + f h = b := by
  classical
  constructor
  · intro d
    let u : {g // Sheet A g} → G := Subtype.val
    obtain ⟨s,_,e⟩ := compatible_primes (fun i => f (u i)) b
      (fun l hl => d l (fun g hg => hl ⟨g,hg⟩))
    rw [← e]
    exact sheet_pair A f hf u (fun i => i.property) s
  · rintro ⟨g,h,hg,hh,rfl⟩ l hl
    rw [map_add,hl g hg,hl h hh,zero_add]

omit hf in
theorem sheet_norm [Fintype G] (t : Slot) (b : blocks A t →ₗ[Bit] Bit) :
    (∀ l : Module.Dual Bit (blocks A t →ₗ[Bit] Bit),
      (∀ g, Sheet A g → l ((normRow A g).comp (blocks A t).subtype) = 0) → l b = 0) ↔
      ∃ g h, Sheet A g ∧ Sheet A h ∧ ∀ a : blocks A t,
        normRow A g a.val + normRow A h a.val = b a := by
  rw [sheet_duality A (fun g => (normRow A g).comp (blocks A t).subtype)
    (fun g h => LinearMap.ext (norm_product A t g h))]
  simp only [LinearMap.ext_iff,LinearMap.add_apply,LinearMap.comp_apply,Submodule.subtype_apply]

end Qdp
