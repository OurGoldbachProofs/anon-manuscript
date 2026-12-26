module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
namespace IQ
open NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Over the integers, 1 has relatively prime coordinates. -/
theorem unit_coordinates (h : Module.finrank ℚ K = 2)
    {r s : ℤ} {x y : 𝓞 K} (he : (r : 𝓞 K)*x + s*y = 1) : IsCoprime r s := by
  apply isCoprime_of_dvd
  · rintro ⟨rfl,rfl⟩
    simp at he
  · rintro z hz _ ⟨a,rfl⟩ ⟨b,rfl⟩
    have hm : algebraMap ℤ (𝓞 K) z * ((a:𝓞 K)*x + b*y) = 1 := by
      rw [algebraMap_int_eq,Int.coe_castRingHom]
      push_cast at he
      rw [← he]
      ring
    have hn := congrArg (Algebra.norm ℤ) hm
    rw [map_mul,Algebra.norm_algebraMap,RingOfIntegers.rank,h,pow_two,map_one,mul_assoc] at hn
    exact hz (IsUnit.of_mul_eq_one _ hn)

/-- Complete 1 to an integral basis using a unimodular change of coordinates. -/
theorem basis_exists (h : Module.finrank ℚ K = 2) :
    ∃ B : Module.Basis (Fin 2) ℤ (𝓞 K), B 0 = 1 := by
  let hr : Module.finrank ℤ (𝓞 K) = 2 := (RingOfIntegers.rank K).trans h
  let e := Module.finBasisOfFinrankEq ℤ (𝓞 K) hr
  let r := e.repr 1 0
  let s := e.repr 1 1
  have he : (r:𝓞 K) * e 0 + s * e 1 = 1 := by
    simpa only [Fin.sum_univ_two, zsmul_eq_mul] using e.sum_repr 1
  obtain ⟨u,v,hu⟩ := unit_coordinates K h he
  have hm := congrArg (Int.castRingHom (𝓞 K)) hu
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom] at hm
  let t : 𝓞 K := u * e 1 - v * e 0
  let b : Fin 2 → 𝓞 K := ![1,t]
  let S := Submodule.span ℤ (Set.range b)
  have h1 : (1:𝓞 K) ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have ht : t ∈ S := Submodule.subset_span ⟨1,rfl⟩
  have hx : e 0 ∈ S := by
    have hx : e 0 = u • (1:𝓞 K) - s • t := by
      rw [zsmul_eq_mul,zsmul_eq_mul]
      unfold t
      linear_combination (u:𝓞 K) * he - (e 0) * hm
    rw [hx]
    exact S.sub_mem (S.smul_mem _ h1) (S.smul_mem _ ht)
  have hy : e 1 ∈ S := by
    have hy : e 1 = v • (1:𝓞 K) + r • t := by
      rw [zsmul_eq_mul,zsmul_eq_mul]
      unfold t
      linear_combination (v:𝓞 K) * he - (e 1) * hm
    rw [hy]
    exact S.add_mem (S.smul_mem _ h1) (S.smul_mem _ ht)
  have hs : ⊤ ≤ S := by
    intro x _
    have := e.sum_repr x
    rw [Fin.sum_univ_two] at this
    rw [← this]
    exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank b hs (by rw [hr,Fintype.card_fin]),?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  rfl

variable (B : Module.Basis (Fin 2) ℤ (𝓞 K))

def constantTerm : ℤ := B.repr (B 1 * B 1) 0

def linearTerm : ℤ := B.repr (B 1 * B 1) 1

omit [NumberField K] in
theorem presentation (h : B 0 = 1) (x : 𝓞 K) :
    (B.repr x 0:𝓞 K) + (B.repr x 1:𝓞 K) * B 1 = x := by
  simpa only [Fin.sum_univ_two,zsmul_eq_mul,h,mul_one] using B.sum_repr x

omit [NumberField K] in
theorem relation (h : B 0 = 1) :
    B 1 * B 1 = constantTerm K B + (linearTerm K B:𝓞 K) * B 1 :=
  (presentation K B h _).symm

omit [NumberField K] in
theorem trace_generator (h : B 0 = 1) :
    Algebra.trace ℤ (𝓞 K) (B 1) = linearTerm K B := by
  rw [Algebra.trace_eq_matrix_trace B,Matrix.trace,Fin.sum_univ_two]
  simp [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,h,linearTerm]

theorem discriminant (h : B 0 = 1) :
    discr K = linearTerm K B * linearTerm K B + 4 * constantTerm K B := by
  have h1 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace B,Matrix.trace,Fin.sum_univ_two]
    simp [Matrix.diag_apply]
  have h2 : Algebra.trace ℤ (𝓞 K) (B 1 * B 1) =
      constantTerm K B * 2 + linearTerm K B * linearTerm K B := by
    have hp : B 1 * B 1 = constantTerm K B • (1:𝓞 K) + linearTerm K B • B 1 := by
      rw [zsmul_eq_mul,mul_one,zsmul_eq_mul,← relation K B h]
    rw [hp,map_add,map_smul,map_smul,h1,trace_generator K B h,smul_eq_mul,smul_eq_mul]
  rw [← discr_eq_discr K B,Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,h,one_mul,mul_one,h1,h2,
    trace_generator K B h]
  ring

end IQ
end
end GRHApex
