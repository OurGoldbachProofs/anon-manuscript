import CentralSimpleAlgebrasAndCubics.AlbertCriterion
import CentralSimpleAlgebrasAndCubics.QuaternionNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Albert

open Surface
universe u
variable {F : Type u} [Field F] {a b c d : F}

def Split (a b : F) : Prop := Nonempty (Q a b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)

/-- Two embeddings of one quadratic field. An algebra homomorphism out of
a field into a nonzero algebra is automatically injective. -/
def Common (a b c d : F) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra F K), Module.finrank F K = 2 ∧
    Nonempty (K →ₐ[F] Q a b) ∧ Nonempty (K →ₐ[F] Q c d)

theorem common_of_equal {p : Q a b} {q : Q c d} (hp : p.re = 0) (hq : q.re = 0)
    (he : square p = square q) (hn : ¬IsSquare (square p)) : Common a b c d := by
  have : Fact (¬ IsSquare (square p)) := ⟨hn⟩
  refine ⟨QuadraticAlgebra F (square p) 0, inferInstance, inferInstance,
    QuadraticAlgebra.finrank_eq_two _ _, ⟨QuadraticAlgebra.lift ⟨p,?_⟩⟩,
    ⟨QuadraticAlgebra.lift ⟨q,?_⟩⟩⟩
  · rw [pure_square hp, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
  · rw [pure_square hq, he, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]

variable [NeZero (2 : F)]

theorem square_split (ha : a ≠ 0) (hb : b ≠ 0) {p : Q a b} (hp : p.re = 0)
    (hn : p ≠ 0) (h : IsSquare (square p)) : Split a b := by
  by_cases hr : IsSquare a
  · obtain ⟨r,hr⟩ := hr
    exact ⟨splitQuaternion r ha (by rw [sq, ← hr]) hb⟩
  obtain ⟨s,hs⟩ := h
  have e : s^2 - a*p.imI^2 - b*(p.imJ^2-a*p.imK^2) = 0 := by
    unfold square at hs
    linear_combination -hs
  let D := p.imJ^2-a*p.imK^2
  have hd : D ≠ 0 := by
    intro hD
    obtain ⟨hj,hk⟩ := norm_anis hr hD
    rw [show p.imJ^2-a*p.imK^2 = 0 from hD, mul_zero, sub_zero] at e
    exact hn (QuaternionAlgebra.ext hp (norm_anis hr e).2 hj hk)
  apply (split_iff_norm ha hb).mpr
  refine ⟨(s*p.imJ-a*p.imI*p.imK)/D,(p.imI*p.imJ-s*p.imK)/D,?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,eq_div_iff (pow_ne_zero 2 hd)]
  unfold D
  linear_combination -(p.imJ^2-a*p.imK^2)*e

theorem split_nilpotent (ha : a ≠ 0) (hb : b ≠ 0) (h : Split a b) :
    ∃ p : Q a b, p.re = 0 ∧ p ≠ 0 ∧ square p = 0 := by
  obtain ⟨s,t,e⟩ := (split_iff_norm ha hb).mp h
  refine ⟨⟨0,b,a*t,s⟩, rfl, fun he => hb (congrArg QuaternionAlgebra.imI he), ?_⟩
  simp only [square]
  linear_combination a*b*e

theorem quadratic_generator (K : Type*) [Field K] [Algebra F K]
    (hd : Module.finrank F K = 2) :
    ∃ (r : F) (z : K), ¬ IsSquare r ∧ z * z = algebraMap F K r := by
  have : Algebra.IsQuadraticExtension F K := ⟨hd⟩
  obtain ⟨m,n,⟨e⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := F) (A := K)
  let z : K := e.symm ⟨-n,2⟩
  have hz : e z = ⟨-n,2⟩ := e.apply_symm_apply _
  have ez : z*z = algebraMap F K (n^2 + 4*m) := by
    apply e.injective
    rw [map_mul, hz, e.commutes]
    ext <;> simp [-map_pow] <;> ring
  refine ⟨n^2 + 4*m,z,?_,ez⟩
  rintro ⟨s,hs⟩
  rw [hs, map_mul, ← sq, ← sq] at ez
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ez with h | h
  · rw [h, e.commutes] at hz
    exact NeZero.ne (2 : F) (by simpa using congrArg QuadraticAlgebra.im hz.symm)
  · rw [h, map_neg, e.commutes] at hz
    exact NeZero.ne (2 : F) (by simpa using congrArg QuadraticAlgebra.im hz.symm)

theorem pure_root {p : Q a b} {r : F} (hn : ¬IsSquare r)
    (h : p * p = algebraMap F (Q a b) r) : p.re = 0 ∧ square p = r ∧ p ≠ 0 := by
  have hp : p.re = 0 := by
    by_contra hne
    have ht := mul_ne_zero (NeZero.ne (2 : F)) hne
    have hi := congrArg QuaternionAlgebra.imI h
    have hj := congrArg QuaternionAlgebra.imJ h
    have hk := congrArg QuaternionAlgebra.imK h
    have hr := congrArg QuaternionAlgebra.re h
    simp [QuaternionAlgebra.algebraMap_eq] at hi hj hk hr
    have hI := (mul_eq_zero.mp (show 2*p.re*p.imI = 0 by linear_combination hi)).resolve_left ht
    have hJ := (mul_eq_zero.mp (show 2*p.re*p.imJ = 0 by linear_combination hj)).resolve_left ht
    have hK := (mul_eq_zero.mp (show 2*p.re*p.imK = 0 by linear_combination hk)).resolve_left ht
    exact hn ⟨p.re, by simpa [hI,hJ,hK] using hr.symm⟩
  have hs := (algebraMap F (Q a b)).injective ((pure_square hp).symm.trans h)
  refine ⟨hp,hs,?_⟩
  intro h0
  rw [← hs, h0] at hn
  exact hn (by simp [square])

theorem common_isotropic (h : Common a b c d) : Isotropic a b c d := by
  obtain ⟨K,_,_,hd,⟨i⟩,⟨j⟩⟩ := h
  obtain ⟨r,z,hn,hz⟩ := quadratic_generator K hd
  obtain ⟨hi,ei,ni⟩ := pure_root (p := i z) hn (by rw [← map_mul,hz,i.commutes])
  obtain ⟨hj,ej,_⟩ := pure_root (p := j z) hn (by rw [← map_mul,hz,j.commutes])
  exact isotropic_iff.mpr fun ha => ni (anisotropic_iff.mp ha _ _ hi hj (ei.trans ej.symm)).1

theorem isotropic_iff_link (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Isotropic a b c d ↔ Split a b ∨ Split c d ∨ Common a b c d := by
  constructor
  · rw [isotropic_iff, anisotropic_iff]
    intro h
    push Not at h
    obtain ⟨p,q,hp,hq,he,hn⟩ := h
    by_cases hs : IsSquare (square p)
    · by_cases h0 : p = 0
      · exact .inr (.inl (square_split hc hd hq (hn h0) (he ▸ hs)))
      · exact .inl (square_split ha hb hp h0 hs)
    exact .inr (.inr (common_of_equal hp hq he hs))
  · rintro (h|h|h)
    · obtain ⟨p,hp,hn,e⟩ := split_nilpotent ha hb h
      exact isotropic_iff.mpr fun h' => hn (anisotropic_iff.mp h' p 0 hp rfl
        (by simp [square] at e ⊢; exact e)).1
    · obtain ⟨q,hq,hn,e⟩ := split_nilpotent hc hd h
      exact isotropic_iff.mpr fun h' => hn (anisotropic_iff.mp h' 0 q rfl hq
        (by simp [square] at e ⊢; exact e.symm)).2
    · exact common_isotropic h

theorem albert (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (Singular (Pair a b c d) ↔ Isotropic a b c d) ∧
    (Singular (Pair a b c d) ↔ Split a b ∨ Split c d ∨ Common a b c d) := by
  have := biquaternion_simple ha hb hc hd
  exact ⟨zero_divisor_iff, zero_divisor_iff.trans (isotropic_iff_link ha hb hc hd)⟩

end Albert
end CentralSimpleAlgebrasAndCubics

