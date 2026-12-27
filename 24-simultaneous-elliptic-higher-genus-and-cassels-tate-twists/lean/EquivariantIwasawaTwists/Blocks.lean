import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists
namespace Blocks
open Representation LinearMap Module
noncomputable section
variable {k G V W U : Type} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {ρ : Representation k G V}
  {σ : Representation k G W} {τ : Representation k G U}

/-- Retraction and direct-sum projection on an actual invariant subspace. -/
theorem split [Finite G] (card : IsUnit (Nat.card G : k))
    (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) :
    ∃ p : σ.IntertwiningMap ρ, (∀ x, p (f x) = x) ∧
      (∀ y, ∃ z, p z = 0 ∧ y = f (p y) + z) := by
  let _ : NeZero (Nat.card G : k) := ⟨card.ne_zero⟩
  let F := IntertwiningMap.equivLinearMapAsModule ρ σ f
  have inj : Function.Injective F := hf
  obtain ⟨P,h⟩ := MonoidAlgebra.exists_leftInverse_of_injective F (ker_eq_bot.mpr inj)
  let p := (IntertwiningMap.equivLinearMapAsModule σ ρ).symm P
  have inv (x : V) : p (f x) = x := DFunLike.congr_fun h x
  refine ⟨p,inv,fun y => ⟨y - f (p y),?_,?_⟩⟩
  · rw [map_sub, inv, sub_self]
  · abel

def Stable (σ : Representation k G W) (B : LinearMap.BilinForm k W) :=
  ∀ g x y, B (σ g x) (σ g y) = B x y

lemma transport (B : LinearMap.BilinForm k W) (h : Stable σ B) (g : G) (x y : W) :
    B (σ g x) y = B x (σ g⁻¹ y) := by
  simpa [← mul_apply_eq_comp, ← map_mul] using h g x (σ g⁻¹ y)

def cross (B : LinearMap.BilinForm k W) (h : Stable σ B)
    (f : ρ.IntertwiningMap σ) (t : τ.IntertwiningMap σ) :
    ρ.IntertwiningMap τ.dual where
  toLinearMap := t.toLinearMap.dualMap.comp (LinearMap.comp B f.toLinearMap)
  isIntertwining' g := by
    ext x y
    change B (f (ρ g x)) (t y) = B (f x) (t (τ g⁻¹ y))
    rw [f.isIntertwining, t.isIntertwining, transport B h]

theorem orthogonal [ρ.IsIrreducible] [τ.dual.IsIrreducible]
    (B : LinearMap.BilinForm k W) (h : Stable σ B) (ne : IsEmpty (ρ.Equiv τ.dual))
    (f : ρ.IntertwiningMap σ) (t : τ.IntertwiningMap σ) (x : V) (y : U) :
    B (f x) (t y) = 0 := by
  let a := cross B h f t
  have e : a = 0 := (IsIrreducible.bijective_or_eq_zero a).resolve_left
    (fun u => ne.false (a.ofBijective u))
  change a x y = 0
  rw [e]
  rfl

def pairing (ρ : Representation k G V) (τ : Representation k G U)
    (B : LinearMap.BilinForm k W) (σ : Representation k G W) (x : V) (y : U) :
    ρ.IntertwiningMap σ →ₗ[k] τ.IntertwiningMap σ →ₗ[k] k :=
  mk₂ k (fun f t => B (f x) (t y))
    (fun a b c => by change B (a x + b x) (c y) = _; simp)
    (fun a b c => by simp)
    (fun a b c => by change B (a x) (b y + c y) = _; simp)
    (fun a b c => by simp)

/-- Use a retraction of the given copy and the inverse ambient form to
construct a partner. This does not require a trace divided by the dimension. -/
theorem separates [Finite G] [FiniteDimensional k W] [ρ.IsIrreducible]
    (card : IsUnit (Nat.card G : k))
    (B : LinearMap.BilinForm k W) (h : Stable σ B) (nd : B.Nondegenerate)
    (L : τ.IntertwiningMap ρ.dual) {x : V} {y : U} (unit : L y x ≠ 0)
    (f : ρ.IntertwiningMap σ) (ne : f ≠ 0) :
    ∃ t : τ.IntertwiningMap σ, B (t y) (f x) ≠ 0 := by
  obtain ⟨p,hp,_⟩ := split card f ((IsIrreducible.injective_or_eq_zero f).resolve_right ne)
  let e := B.toDual nd
  let T := e.symm.toLinearMap.comp (p.toLinearMap.dualMap.comp L.toLinearMap)
  have eq (u : U) (w : W) : B (T u) w = L u (p w) :=
    DFunLike.congr_fun (e.apply_symm_apply (p.toLinearMap.dualMap (L u))) w
  have inter (g : G) : T.comp (τ g) = (σ g).comp T := by
    ext u
    apply e.injective
    ext w
    change B (T (τ g u)) w = B (σ g (T u)) w
    rw [eq,transport B h,eq,p.isIntertwining,L.isIntertwining]
    rfl
  refine ⟨⟨T,inter⟩,?_⟩
  change B (T y) (f x) ≠ 0
  rwa [eq,hp]

theorem duality [Finite G] [FiniteDimensional k W] [ρ.IsIrreducible] [τ.IsIrreducible]
    (card : IsUnit (Nat.card G : k)) (B : LinearMap.BilinForm k W)
    (h : Stable σ B) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (L : τ.IntertwiningMap ρ.dual) (R : ρ.IntertwiningMap τ.dual)
    {x : V} {y : U} (left : L y x ≠ 0) (right : R x y ≠ 0) :
    (∀ f : ρ.IntertwiningMap σ, (∀ t, pairing ρ τ B σ x y f t = 0) → f = 0) ∧
    (∀ t : τ.IntertwiningMap σ, (∀ f, pairing ρ τ B σ x y f t = 0) → t = 0) := by
  constructor
  · intro f hf
    by_contra ne
    obtain ⟨t,ht⟩ := separates card B h nd L left f ne
    exact ht ((alt.neg_eq _ _).symm.trans (neg_eq_zero.mpr (hf t)))
  · intro t ht
    by_contra ne
    obtain ⟨f,hf⟩ := separates card B h nd R right t ne
    exact hf (ht f)

end
end Blocks
end EquivariantIwasawaTwists
