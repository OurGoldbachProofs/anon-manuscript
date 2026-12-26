import Mathlib.RingTheory.TensorProduct.Nontrivial
import AlgebraicLifting.EffectiveNS.BiForms

/-! Descent of normalized solutions by scalar extension and the weak Nullstellensatz. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS.Biprojective

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open scoped TensorProduct

variable {K L R : Type} [Field K] [Field L] [CommRing R] {d : Degrees}

/-- Nontrivial common target for two specializations with the same kernel. -/
theorem common_target (f : R →+* K) (g : R →+* L)
    (h : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (u : K →+* T) (v : L →+* T), ∀ a, u (f a) = v (g a) := by
  let B := R ⧸ RingHom.ker f
  let g' : B →+* L := Ideal.Quotient.lift _ g (fun a ha => (h a).mp ha)
  have hg : Function.Injective g' := by
    apply (injective_iff_map_eq_zero g').mpr
    intro a ha
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h _).mpr ha)
  let _ : Algebra B K := f.kerLift.toAlgebra
  let _ : Algebra B L := g'.toAlgebra
  have nt := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    B K L f.kerLift_injective hg
  let u : K →ₐ[B] K ⊗[B] L := Algebra.TensorProduct.includeLeft
  let v : L →ₐ[B] K ⊗[B] L := Algebra.TensorProduct.includeRight
  refine ⟨K ⊗[B] L,inferInstance,nt,u.toRingHom,v.toRingHom,fun a => ?_⟩
  let z : B := Ideal.Quotient.mk _ a
  exact (u.commutes z).trans (v.commutes z).symm

variable [IsAlgClosed K]

/-- The four chart coordinates have a simultaneous specialization over the
original algebraically closed field. -/
theorem chart_descent {T : Type} [CommRing T] [Nontrivial T]
    (u : K →+* T) (c : Index d → K) (y : Coord → T)
    (hy : ∀ j, ∃ i, Sum.elim id id i = j ∧ y i = 1)
    (hz : ∀ i, value (u ∘ c) i y = 0) :
    ∃ x : Coord → K, Admissible x ∧ ∀ i, value c i x = 0 := by
  let _ := u.toAlgebra
  let φ := aeval (R := K) y
  obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top φ)
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hs (p : MvPolynomial Coord K) (hp : aeval y p = 0) : eval x p = 0 := by
    rw [← aeval_eq_eval,← mem_vanishingIdeal_singleton_iff,← hx]
    exact hsub hp
  refine ⟨x,fun j => ?_,fun i => ?_⟩
  · obtain ⟨k,hk,he⟩ := hy j
    have hu := hs (X k - 1) (by simp [he])
    rw [map_sub,eval_X,map_one,sub_eq_zero] at hu
    exact ⟨k,hk,hu ▸ one_ne_zero⟩
  rw [← eval_form]
  apply hs
  rw [aeval_form]
  exact hz i

theorem transfer (f : R →+* K) (g : R →+* L) (h : ∀ a, f a = 0 ↔ g a = 0)
    (c : Index d → R) (z : Coord → L)
    (hn : ∀ j, ∃ i, Sum.elim id id i = j ∧ z i = 1)
    (hz : ∀ i, value (g ∘ c) i z = 0) :
    ∃ x : Coord → K, Admissible x ∧ ∀ i, value (f ∘ c) i x = 0 := by
  obtain ⟨T,hT,hne,u,v,he⟩ := common_target f g h
  apply chart_descent u _ (v ∘ z)
  · intro j
    obtain ⟨k,hk,hk'⟩ := hn j
    exact ⟨k,hk,by simp [hk']⟩
  intro i
  rw [show u ∘ f ∘ c = v ∘ g ∘ c from funext fun a => he (c a),← map_value,hz,map_zero]

end AlgebraicLifting.EffectiveNS.Biprojective
