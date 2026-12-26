import TwistCompatibility.Elliptic.SharpCounts.EqPolar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Elliptic.SharpCounts
open Matrix Module Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency
open Boundary.EqNine
variable {K : Type} [Field K] {n : ℕ}

variable {m g l d : ℕ}
namespace Slice
variable (S : Slice K n d) (E : Axis K)

def a (x y : Col K d) := E.a • (S.Z *ᵥ x) + E.b • (S.Z *ᵥ y)
def b (x y : Col K d) := E.c • (S.Z *ᵥ x) + E.d • (S.Z *ᵥ y)

theorem onto [CharP K 2] (u v : Col K d) :
    ∃ x y, S.Z *ᵥ u = S.a E x y ∧ S.Z *ᵥ v = S.b E x y := by
  obtain ⟨x,y,rfl,rfl⟩ := change_axis E u v
  exact ⟨x,y,by rw [mulVec_add,mulVec_smul,mulVec_smul]; rfl,
    by rw [mulVec_add,mulVec_smul,mulVec_smul]; rfl⟩

def block (M : Matrix (Fin n) (Fin n) K) := (M * S.Z).submatrix S.i id

theorem block_mul (M : Matrix (Fin n) (Fin n) K) (x : Col K d) (i : Fin d) :
    (S.block M *ᵥ x) i = (M *ᵥ S.Z *ᵥ x) (S.i i) := by
  rw [mulVec_mulVec]
  rfl

variable [CharP K 2]
theorem paired (M : Matrix (Fin n) (Fin n) K) (i : Fin d) (x y z : Col K d) :
    let A := S.a E x y
    let B := S.b E x y
    let C := S.a E 0 z
    let D := S.b E 0 z
    let j := S.i i
    A j * D j + B j * C j + (A j * (M *ᵥ D) j + B j * (M *ᵥ C) j +
      C j * (M *ᵥ B) j + D j * (M *ᵥ A) j) = cross (S.block M) x z i := by
  simp only [a,b,mulVec_zero,smul_zero,zero_add,cross,block_mul,mulVec_add,mulVec_smul,
    Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,section_eq]
  have h := E.symp
  grind

end Slice

namespace Form
variable [CharP K 2] (D : Form K n m g l) (S : Slice K n d) (E : Axis K) (t : Col K m)

theorem err_zero (he : Aligned E D.r D.s d) (x y z : Col K d) (i : Fin d) (j : Fin m) :
    D.err (S.i i) (S.a E x y) (S.b E x y) (S.a E 0 z) (S.b E 0 z) j = 0 := by
  rcases he with h|⟨hd,rfl⟩
  · have ht := h j
    simp only [err,Slice.a,Slice.b,mulVec_zero,smul_zero,zero_add,Pi.smul_apply,smul_eq_mul,Form.h,
      mulVec_smul]
    grind
  have hs (w v : Col K d) : w i * (D.A.B *ᵥ S.Z *ᵥ v) j =
      v i * (D.A.B *ᵥ S.Z *ᵥ w) j := by
    have hi (k : Fin d) : k = i := by omega
    rw [mulVec_mulVec,mulVec_mulVec]
    simp only [mulVec,dotProduct,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [hi k]
    ring
  have h₁ := hs x z
  have h₂ := hs y z
  simp only [err,Slice.a,Slice.b,standard,mulVec_zero,one_smul,zero_smul,zero_add,add_zero,
    h,S.section_eq,Pi.zero_apply]
  grind

def restrict (x y : Col K d) (i : Fin d) :=
  D.eqs t (S.x₀ + S.a E x y) (S.y₀ + S.b E x y) (S.i i)

theorem shape (he : Aligned E D.r D.s d) :
    Shape (D.restrict S E t) (S.block (D.M t)) := by
  intro x y z
  have hu : S.a E x (y+z) = S.a E x y + S.a E 0 z := by
    simp [Slice.a,mulVec_add,smul_add,add_assoc]
  have hv : S.b E x (y+z) = S.b E x y + S.b E 0 z := by
    simp [Slice.b,mulVec_add,smul_add,add_assoc]
  funext i
  have h := S.paired E (D.M t) i x y z
  dsimp only at h
  simp only [Pi.add_apply,Pi.sub_apply,restrict,hu,hv,
    show S.a E 0 0 = 0 by simp [Slice.a],show S.b E 0 0 = 0 by simp [Slice.b],add_zero]
  rw [← add_assoc,← add_assoc S.y₀,polar,D.group_terms]
  simp only [D.err_zero S E he,sum_const_zero,add_zero,h]

end Form

end TwistCompatibility.Elliptic.SharpCounts
