import CentralSimpleAlgebrasAndCubics.CentralBrauer
import CentralSimpleAlgebrasAndCubics.CentralWedderburn
import CentralSimpleAlgebrasAndCubics.Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

/-! The finite field and real cases in the Brauer quotient. -/

open Module Surface

universe u

attribute [-instance] littleWedderburn in
/-- A finite division algebra whose matrix algebra is central is the ground field. -/
theorem scalarSurjective (F D : Type*) [Field F] [DivisionRing D] [Algebra F D]
    [Finite D] (n : ℕ) [NeZero n] [Algebra.IsCentral F (Matrix (Fin n) (Fin n) D)] :
    Function.Surjective (algebraMap F D) := by
  intro x
  let f : D →ₐ[F] Matrix (Fin n) (Fin n) D := Matrix.scalarAlgHom (Fin n) F
  have hx : f x ∈ Subalgebra.center F (Matrix (Fin n) (Fin n) D) := by
    rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
    exact ⟨x, Subalgebra.mem_center_iff.mpr (fun y => finiteCommute y x), rfl⟩
  obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff F).mp hx
  have hf : Function.Injective f := RingHom.injective f.toRingHom
  exact ⟨r, hf ((f.commutes r).trans hr.symm)⟩

attribute [-instance] littleWedderburn in
theorem finiteSplit (F A : Type*) [Field F] [Finite F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [IsSimpleRing A] [Algebra.IsCentral F A] :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (A ≃ₐ[F] Matrix (Fin n) (Fin n) F) := by
  have := IsArtinianRing.of_finite F A
  obtain ⟨n, hn, D, dr, alg, fd, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  have : Finite D := Module.finite_of_finite F
  have := Algebra.IsCentral.of_algEquiv F _ _ e
  let d := AlgEquiv.ofBijective (Algebra.ofId F D)
    ⟨(algebraMap F D).injective, scalarSurjective F D n⟩
  exact ⟨n, hn.out, ⟨e.trans d.symm.mapMatrix⟩⟩

theorem finiteClass (F : Type u) [Field F] [Finite F] (c : BrauerGroup.{u,u} F) :
    c = baseClass F := by
  refine Quotient.inductionOn c (fun A => ?_)
  obtain ⟨n, hn, ⟨e⟩⟩ := finiteSplit F A
  have : NeZero n := ⟨hn⟩
  exact splitClass F A e

theorem finiteBrauer (F : Type u) [Field F] [Finite F] : Subsingleton (BrauerGroup.{u,u} F) :=
  ⟨fun x y => (finiteClass F x).trans (finiteClass F y).symm⟩

theorem realCentral : Algebra.IsCentral ℝ (Quaternion ℝ) := by
  have : IsAzumaya ℝ (Quaternion ℝ) :=
    quaternion_azumaya (isUnit_iff_ne_zero.mpr (by norm_num))
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num))
  infer_instance

noncomputable def realClass : BrauerGroup.{0,0} ℝ :=
  let _ := realCentral
  classOf ℝ (Quaternion ℝ)

/-- The Hamilton algebra survives arbitrary matrix stabilization. -/
theorem realClass_ne : realClass ≠ baseClass ℝ := by
  have := realCentral
  intro h
  have hv := divisionClassRank ℝ (Quaternion ℝ) h
  rw [Quaternion.finrank_eq_four] at hv
  contradiction

theorem realBrauer : Nontrivial (BrauerGroup.{0,0} ℝ) :=
  ⟨realClass, baseClass ℝ, realClass_ne⟩

theorem hamilton :
    finrank ℝ (Quaternion ℝ) = 4 ∧
    (∀ x : Quaternion ℝ, x ≠ 0 → IsUnit x) ∧
    qi (-1 : ℝ) (-1) * qj (-1 : ℝ) (-1) ≠ qj (-1 : ℝ) (-1) * qi (-1 : ℝ) (-1) ∧
    IsEmpty (Quaternion ℝ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨Quaternion.finrank_eq_four, fun x hx => isUnit_iff_ne_zero.mpr hx, ?_, ?_⟩
  · intro h
    have hh := congrArg QuaternionAlgebra.imK h
    norm_num [qi, qj] at hh
  · have := realCentral
    exact ⟨fun e => realClass_ne (splitClass ℝ (Quaternion ℝ) e)⟩

theorem finiteRealWall (F : Type u) [Field F] [Finite F] :
    Subsingleton (BrauerGroup.{u,u} F) ∧ Nontrivial (BrauerGroup.{0,0} ℝ) :=
  ⟨finiteBrauer F, realBrauer⟩

end Central
end CentralSimpleAlgebrasAndCubics
