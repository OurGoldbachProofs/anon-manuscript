import AlgebraicLifting.EffectiveNS.BiTransfer
import AlgebraicLifting.MultiResultant.Forms

/-! Descent of normalized solutions by scalar extension and the weak Nullstellensatz. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open MvPolynomial Finset MixedVolume Projective ProjectiveEq

open scoped TensorProduct

variable {K L R : Type} [Field K] [Field L] [CommRing R]
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
  {τ : ι → β} {d : Option ι → β → ℕ}
variable [IsAlgClosed K]

/-- The chart coordinates have a simultaneous specialization over the
original algebraically closed field. -/
theorem chart_descent {T : Type} [CommRing T] [Nontrivial T]
    (u : K →+* T) (c : Index τ d → K) (y : β ⊕ ι → T)
    (hy : ∀ j, ∃ i, Sum.elim id τ i = j ∧ y i = 1)
    (hz : ∀ i, value (u ∘ c) i y = 0) :
    ∃ x : β ⊕ ι → K, Admissible τ x ∧ ∀ i, value c i x = 0 := by
  let _ := u.toAlgebra
  let φ := aeval (R := K) y
  obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top φ)
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hs (p : MvPolynomial (β ⊕ ι) K) (hp : aeval y p = 0) : eval x p = 0 := by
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
    (c : Index τ d → R) (z : β ⊕ ι → L)
    (hn : ∀ j, ∃ i, Sum.elim id τ i = j ∧ z i = 1)
    (hz : ∀ i, value (g ∘ c) i z = 0) :
    ∃ x : β ⊕ ι → K, Admissible τ x ∧ ∀ i, value (f ∘ c) i x = 0 := by
  obtain ⟨T,hT,hne,u,v,he⟩ := EffectiveNS.Biprojective.common_target f g h
  apply chart_descent u _ (v ∘ z)
  · intro j
    obtain ⟨k,hk,hk'⟩ := hn j
    exact ⟨k,hk,by simp [hk']⟩
  intro i
  rw [show u ∘ f ∘ c = v ∘ g ∘ c from funext fun a => he (c a),← map_value,hz,map_zero]

end AlgebraicLifting.MultiResultant
