import TwistCompatibility.Genus2.NonSplit.Cycles
import TwistCompatibility.Genus2.NonSplit.Etale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

open Polynomial
variable {K E I : Type} [Field K] [Field E] [Algebra K E] [Fintype I]
variable {f : I → K[X]} {q : Bool}

/-- `none` denotes infinity. The switch is true exactly in the odd-degree chart. -/
def Branch (f : I → K[X]) (q : Bool) : Option E → Prop
  | none => q = true
  | some x => aeval x (∏ i, f i) = 0

structure Roots (f : I → K[X]) (q : Bool) (E : Type) [Field E] [Algebra K E] where
  r : Fin 6 → Option E
  inj : Function.Injective r
  exactRoots : ∀ x, x ∈ Set.range r ↔ Branch f q x
  coprime : Pairwise (fun i j => IsCoprime (f i) (f j))

namespace Roots
variable (R : Roots f q E)

theorem closed (g : E ≃ₐ[K] E) (i : Fin 6) :
    ∃ j, R.r j = (R.r i).map g := by
  have h := (R.exactRoots _).mp (Set.mem_range_self i)
  apply (R.exactRoots _).mpr
  cases he : R.r i with
  | none => rw [he] at h; exact h
  | some x =>
    rw [he] at h
    change aeval (g x) _ = 0
    rw [aeval_algHom_apply,h,map_zero]

def action (g : E ≃ₐ[K] E) : Perm :=
  Equiv.ofBijective (fun i => (R.closed g i).choose) (Finite.injective_iff_bijective.mp (by
    intro i j he
    apply R.inj
    apply Option.map_injective g.injective
    exact (R.closed g i).choose_spec.symm.trans
      ((congrArg R.r he).trans (R.closed g j).choose_spec)))

theorem conjugate (g : E ≃ₐ[K] E) (i : Fin 6) : R.r (R.action g i) = (R.r i).map g :=
  (R.closed g i).choose_spec

theorem action_mul (g h : E ≃ₐ[K] E) : R.action (g*h) = R.action g * R.action h := by
  apply Equiv.ext
  intro i
  apply R.inj
  rw [Equiv.Perm.mul_apply,conjugate,conjugate,conjugate,Option.map_map]
  rfl

def Split : Prop := ∀ i x, R.r i = some x → x ∈ Set.range (algebraMap K E)

theorem split_iff [FiniteDimensional K E] [IsGalois K E] :
    R.Split ↔ invariants R.action = ⊤ := by
  rw [full_invariants]
  constructor
  · intro hs g
    apply Equiv.ext
    intro i
    apply R.inj
    rw [conjugate,Equiv.Perm.one_apply]
    cases he : R.r i with
    | none => rfl
    | some x =>
      obtain ⟨a,rfl⟩ := hs i x he
      simp [g.commutes]
  intro h i x hi
  rw [← IntermediateField.mem_bot,IsGalois.mem_bot_iff_fixed]
  intro g
  have e := R.conjugate g i
  rw [h,Equiv.Perm.one_apply,hi] at e
  exact (Option.some.inj e).symm

def OnFactor (f : I → K[X]) : Option E → Option I → Prop
  | none, j => j = none
  | some x, some j => aeval x (f j) = 0
  | some _, none => False

theorem locate (i : Fin 6) : ∃ j, OnFactor f (R.r i) j := by
  have h := (R.exactRoots _).mp (Set.mem_range_self i)
  cases he : R.r i with
  | none => exact ⟨none,rfl⟩
  | some x =>
    rw [he] at h
    change aeval x (∏ i, f i) = 0 at h
    rw [map_prod,Finset.prod_eq_zero_iff] at h
    obtain ⟨j,_,hj⟩ := h
    exact ⟨some j,hj⟩

def component (i : Fin 6) := (R.locate i).choose

theorem locate_iff (i : Fin 6) (j : Option I) : R.component i = j ↔ OnFactor f (R.r i) j := by
  have h : OnFactor f (R.r i) (R.component i) := (R.locate i).choose_spec
  constructor
  · rintro rfl; exact h
  intro hj
  generalize R.component i = k at *
  cases he : R.r i <;> rw [he] at h hj
  · exact h.trans hj.symm
  rename_i x
  cases k with
  | none => exact False.elim h
  | some a =>
    cases j with
    | none => exact False.elim hj
    | some b =>
      by_contra ne
      have ht := (R.coprime (show a ≠ b from fun hab => ne (congrArg some hab))).map
        (aeval x).toRingHom
      exact ht.ne_zero_or_ne_zero.elim (fun hh => hh h) (fun hh => hh hj)

theorem constant_on_orbits (g : E ≃ₐ[K] E) (i : Fin 6) :
    R.component (R.action g i) = R.component i := by
  have h := (R.locate_iff i (R.component i)).mp rfl
  rw [locate_iff,conjugate]
  cases he : R.r i <;> rw [he] at h
  · exact h
  rename_i x
  cases hj : R.component i <;> rw [hj] at h
  · exact False.elim h
  rename_i j
  change aeval (g x) (f j) = 0
  change aeval x (f j) = 0 at h
  rw [aeval_algHom_apply,h,map_zero]

end Roots

end TwistCompatibility.Genus2.NonSplit
