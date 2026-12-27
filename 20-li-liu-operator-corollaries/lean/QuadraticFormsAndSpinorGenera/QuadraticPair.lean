import QuadraticFormsAndSpinorGenera.Hyperbolic
import QuadraticFormsAndSpinorGenera.Cassels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera

namespace Cassels
open Module

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
    {a : ι → F} {d : F}

theorem coeff_zero (s : E) (hs : s ^ 2 = algebraMap F E (-d)) (hn : ¬ IsSquare (-d))
    (x y : F) (h : algebraMap F E x + algebraMap F E y * s = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    simpa using h
  have e : algebraMap F E (-x / y) = s := by
    rw [map_div₀,map_neg,div_eq_iff (by simpa using hy)]
    linear_combination -h
  apply False.elim
  apply hn
  refine ⟨-x / y,(algebraMap F E).injective ?_⟩
  rw [map_mul,e,← sq,hs]

theorem root_basis (s : E) (hs : s ^ 2 = algebraMap F E (-d))
    (basis : ∀ z : E, ∃ x y : F, z = algebraMap F E x + algebraMap F E y * s)
    (hn : ¬ IsSquare (-d)) :
    ∃ e : (F × F) ≃ₗ[F] E, ∀ w : F × F, e w = algebraMap F E w.1 + algebraMap F E w.2 * s := by
  let f : F × F →ₗ[F] E :=
    { toFun := fun w => algebraMap F E w.1 + algebraMap F E w.2 * s
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp [Algebra.smul_def]; ring }
  have hj : Function.Injective f := by
    intro u v e
    have eq : f (u - v) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨l,r⟩ := coeff_zero s hs hn (u-v).1 (u-v).2 eq
    exact sub_eq_zero.mp (Prod.ext l r)
  have ho : Function.Surjective f := by
    intro z
    obtain ⟨x,y,h⟩ := basis z
    exact ⟨(x,y),h.symm⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hj,ho⟩, fun _ => rfl⟩

variable [NeZero (2 : F)]

theorem components (s : E) (hs : s ^ 2 = algebraMap F E (-d)) (hn : ¬ IsSquare (-d))
    (x y : ι → F) (h : diag (algebraMap F E ∘ a)
      (fun i => algebraMap F E (y i) + algebraMap F E (x i) * s) = 0) :
    pair a x y = 0 ∧ diag a y = d * diag a x := by
  let j := algebraMap F E
  have e := expand (j ∘ a) (j ∘ y) (j ∘ x) 1 s
  simp only [Function.comp_apply,one_mul,mul_comm s] at e
  have w : j (diag a y - d * diag a x) + j (2 * pair a x y) * s = 0 := by
    rw [map_sub,map_mul,map_mul,map_ofNat,pair_comm,map_pair,map_diag,map_diag]
    change s^2 = j (-d) at hs
    rw [map_neg] at hs
    linear_combination h - e - diag (j ∘ a) (j ∘ x) * hs
  obtain ⟨p,q⟩ := coeff_zero s hs hn _ _ w
  exact ⟨(mul_eq_zero.mp q).resolve_left (NeZero.ne _),sub_eq_zero.mp p⟩

theorem hyperbolic_pair (ha : Anis a) (s : E) (hs : s ^ 2 = algebraMap F E (-d))
    (basis : ∀ z : E, ∃ x y : F, z = algebraMap F E x + algebraMap F E y * s)
    (hn : ¬ IsSquare (-d)) (hh : Hyperbolic (diag (algebraMap F E ∘ a))) (x : ι → F) :
    ∃ y, pair a x y = 0 ∧ diag a y = d * diag a x := by
  obtain ⟨S,dim,iso⟩ := hh
  obtain ⟨e,he⟩ := root_basis s hs basis hn
  have : Module.Finite F E := Module.Finite.of_surjective e.toLinearMap e.surjective
  let im : S →ₗ[F] (ι → F) :=
    { toFun := fun w i => (e.symm (w.val i)).2
      map_add' := by intros; ext i; simp
      map_smul' := by intros; ext i; simp }
  have repr (w : S) : w.val = fun i => algebraMap F E (e.symm (w.val i)).1 +
      algebraMap F E (im w i) * s := by
    funext i
    exact (e.apply_symm_apply _).symm.trans (he _)
  have inj : Function.Injective im := by
    intro u v h
    let w := u-v
    have hw : im w = 0 := by unfold w; rw [map_sub,h,sub_self]
    let y := fun i => (e.symm (w.val i)).1
    have f : w.val = algebraMap F E ∘ y := by
      have r := repr w
      rw [hw] at r
      simp only [Pi.zero_apply,map_zero,zero_mul,add_zero] at r
      exact r
    have zero := iso w.val w.property
    rw [f,← map_diag] at zero
    have hy := ha y ((map_eq_zero_iff _ (algebraMap F E).injective).mp zero)
    apply sub_eq_zero.mp
    apply Subtype.ext
    change w.val = 0
    rw [f,hy]
    ext
    simp
  have surj : Function.Surjective im := by
    apply (LinearMap.range_eq_top (f := im)).mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm im.range.finrank_le
    have deg := e.finrank_eq
    rw [finrank_prod,finrank_self] at deg
    rw [LinearMap.finrank_range_of_inj inj,← finrank_mul_finrank F E S,← deg,finrank_pi]
    rw [finrank_pi] at dim
    exact dim
  obtain ⟨w,rfl⟩ := surj x
  refine ⟨fun i => (e.symm (w.val i)).1,components s hs hn _ _ ?_⟩
  rw [← repr]
  exact iso _ w.property

end Cassels
end QuadraticFormsAndSpinorGenera
