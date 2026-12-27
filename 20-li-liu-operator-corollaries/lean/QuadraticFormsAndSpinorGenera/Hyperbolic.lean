import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera

open Module LinearMap

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- Witt index criterion on finite dimensional regular quadratic spaces. -/
def Hyperbolic (q : V → K) : Prop :=
  ∃ S : Submodule K V, finrank K V ≤ 2 * finrank K S ∧ ∀ z ∈ S, q z = 0

def SplitHyperbolic (q : V → K) : Prop :=
  ∃ (m : ℕ) (T : V ≃ₗ[K] ((Fin m → K) × (Fin m → K))),
    ∀ x, q x = ∑ i, (T x).1 i * (T x).2 i

theorem split_dimension {S : Type*} [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    {m : ℕ} (x : S →ₗ[K] V) (a b : S →ₗ[K] (Fin m → K))
    (inj : ∀ s, x s = 0 → a s = 0 → b s = 0 → s = 0)
    (q : V → K) (h : ∀ s, q (x s) + ∑ i, a s i * b s i = 0) :
    finrank K S ≤ finrank K (x.comp b.ker.subtype).range + m := by
  let f := x.comp b.ker.subtype
  let g : f.ker →ₗ[K] Dual K (Fin m → K) :=
    (dotProductEquiv K (Fin m)).toLinearMap.comp
      (a.comp (b.ker.subtype.comp f.ker.subtype))
  have mem (t : f.ker) : g t ∈ b.range.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨s,rfl⟩
    have hx : x t.val.val = 0 := t.property
    have hb : b t.val.val = 0 := t.val.property
    have ht := h (t.val.val + s)
    rw [map_add, hx, zero_add, map_add, map_add, hb, zero_add] at ht
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib] at ht
    change ∑ i, a t.val.val i * b s i = 0
    rw [← add_assoc,add_right_comm] at ht
    simpa only [h s,zero_add] using ht
  let j := g.codRestrict b.range.dualAnnihilator mem
  have hj : Function.Injective j := by
    intro u v huv
    apply sub_eq_zero.mp
    let t := u - v
    have eq : g t = 0 := (map_sub g u v).trans (sub_eq_zero.mpr (congrArg Subtype.val huv))
    have ha : a t.val.val = 0 := (dotProductEquiv K (Fin m)).injective
      (eq.trans (map_zero _).symm)
    exact Subtype.ext (Subtype.ext (inj t.val.val t.property ha t.val.property))
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq b.range
  rw [finrank_pi, Fintype.card_fin] at e
  have i := finrank_le_finrank_of_injective hj
  have j₁ := b.finrank_range_add_finrank_ker
  have j₂ := f.finrank_range_add_finrank_ker
  change finrank K S ≤ finrank K f.range + m
  omega

theorem hyperbolic_cancel [FiniteDimensional K V] [FiniteDimensional K W]
    (q : V → K) (r : W → K)
    (h : Hyperbolic (fun z : V × W => q z.1 + r z.2))
    (hr : SplitHyperbolic r) : Hyperbolic q := by
  obtain ⟨m,T,ht⟩ := hr
  obtain ⟨S, dim, iso⟩ := h
  let x := (fst K V W).comp S.subtype
  let u := T.toLinearMap.comp ((snd K V W).comp S.subtype)
  let a := (fst K _ _).comp u
  let b := (snd K _ _).comp u
  have eq (s : S) : q (x s) + ∑ i, a s i * b s i = 0 := by
    have z : q s.val.1 + r s.val.2 = 0 := iso s s.property
    rw [ht] at z
    exact z
  have inj (s : S) (hx : x s = 0) (ha : a s = 0) (hb : b s = 0) : s = 0 := by
    have z : T s.val.2 = 0 := Prod.ext ha hb
    exact Subtype.ext (Prod.ext hx (T.injective (z.trans (map_zero T).symm)))
  refine ⟨(x.comp b.ker.subtype).range,?_,?_⟩
  · have e := T.finrank_eq
    rw [finrank_prod,finrank_pi,Fintype.card_fin] at e
    rw [finrank_prod,e] at dim
    have w := split_dimension x a b inj q eq
    omega
  · rintro _ ⟨s,rfl⟩
    have z := eq s.val
    rw [show b s.val = 0 from s.property] at z
    change q (x s.val) = 0
    simpa only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] using z

theorem SplitHyperbolic.hyperbolic {q : V → K} (h : SplitHyperbolic q) :
    Hyperbolic q := by
  obtain ⟨m,T,ht⟩ := h
  let f := T.symm.toLinearMap.comp (inl K (Fin m → K) (Fin m → K))
  have hf (x) : T (f x) = (x,0) := T.apply_symm_apply _
  refine ⟨f.range,?_,?_⟩
  · have inj : Function.Injective f :=
      fun x y e => (congrArg Prod.fst (((hf x).symm.trans (congrArg T e)).trans (hf y)))
    rw [T.finrank_eq,finrank_prod,LinearMap.finrank_range_of_inj inj]
    omega
  · rintro _ ⟨x,rfl⟩
    simp [ht,hf]

end QuadraticFormsAndSpinorGenera
