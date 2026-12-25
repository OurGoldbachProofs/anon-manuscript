import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp

namespace GraphMatroidExt
open Function
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem mapTwoVectors (K : Type*) [Field K] [Module K V] (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A : V →ₗ[K] V, Injective A ∧ A u = v := by
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one K hu
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hv
  have aux : ∃ l : V →ₗ[K] K, l u = 1 ∧ l v ≠ 0 := by
    by_cases h : a v = 0
    · by_cases g : b u = 0
      · exact ⟨a + b, by simp [ha,g], by simp [hb,h]⟩
      · exact ⟨(b u)⁻¹ • b, by simp [g], by simp [hb,g]⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨l,h,g⟩ := aux
  let A : V →ₗ[K] V := LinearMap.id + l.smulRight (v - u)
  have he (x : V) : A x = x + l x • (v - u) := rfl
  refine ⟨A, ?_, by rw [he,h,one_smul,add_sub_cancel]⟩
  intro x y e
  have hx (z : V) : l (A z) = l z * l v := by
    rw [he,map_add,map_smul,map_sub,h,smul_eq_mul]
    ring
  have hh := congrArg l e
  rw [hx,hx] at hh
  rw [he,he,mul_right_cancel₀ g hh] at e
  exact add_right_cancel e

def allDirections (A : V →ₗ[K] V) (f : V → V) :=
  ∀ S : V →ₗ[K] V, Injective (A + S) → Injective (fun x => f x + S x)

theorem affineRigidity (A : V →ₗ[K] V) (f : V → V) :
    allDirections A f ↔ ∀ x, f x = A x + f 0 := by
  constructor
  · intro hf x
    by_contra h
    have hx : x ≠ 0 := by intro e; simp [e] at h
    have hv : A x + f 0 - f x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    obtain ⟨B,hB,e⟩ := mapTwoVectors K x _ hx hv
    have hi := hf (B - A) (by simpa using hB)
    apply hx
    apply hi
    simp only [LinearMap.sub_apply, map_zero, e]
    abel
  · intro h S hs x y eq
    apply hs
    simp only [LinearMap.add_apply]
    dsimp only at eq
    rw [h x, h y, add_right_comm (A x), add_right_comm (A y)] at eq
    exact add_right_cancel eq

theorem sharpEndCount [Finite V] (A : V →ₗ[K] V) :
    Nat.card {f // allDirections A f} = Nat.card V := by
  let e : {f // allDirections A f} ≃ V := {
    toFun f := f.val 0
    invFun y := ⟨fun x => A x + y, (affineRigidity A _).mpr (by simp)⟩
    left_inv f := Subtype.ext (funext fun x => ((affineRigidity A f.val).mp f.property x).symm)
    right_inv y := by simp }
  exact Nat.card_congr e

theorem scalarAvoidance {E : Type*} [Field E] [Algebra K E] (z : E)
    (hz : ∀ a : K, z ≠ algebraMap K E a) (a : K) :
    Injective (fun x : E => z * x + a • x) := by
  have hn : z + algebraMap K E a ≠ 0 := by
    intro he
    exact hz (-a) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left he)
  simp_rw [Algebra.smul_def, ← add_mul]
  exact fun _ _ h => mul_left_cancel₀ hn h

end GraphMatroidExt
