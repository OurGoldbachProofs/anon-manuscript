import AlgebraicLifting.ProjectiveEq.Shift

/-! Invariance of the full local algebra under affine translation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective

variable {γ K : Type} [Field K]

theorem shift_local_equiv (g : γ → MvPolynomial γ K) (c x : γ → K) :
    Nonempty (localIntersection (fun i => shift c (g i)) x ≃ₐ[K] localIntersection g (x+c)) := by
  let h (i) := shift c (g i)
  let q := localReduction h x
  let r := localReduction g (x+c)
  have h₁ (p) (hp : eval x p ≠ 0) : IsUnit ((r.comp (shift (-c))) p) := by
    apply local_unit g (x := x+c) (b := shift (-c) p)
    rwa [eval_shift,add_neg_cancel_right]
  have h₂ (i) : (r.comp (shift (-c))) (h i) = 0 := by
    unfold h
    rw [AlgHom.comp_apply,unshift]
    exact local_row g (x+c) i
  obtain ⟨φ,hφ⟩ := local_lift (f := h) (x := x) (R := localIntersection g (x+c))
    (r.comp (shift (-c))) h₁ h₂
  have h₃ (p) (hp : eval (x+c) p ≠ 0) : IsUnit ((q.comp (shift c)) p) :=
    local_unit h (x := x) (b := shift c p) (by rwa [eval_shift])
  obtain ⟨ψ,hψ⟩ := local_lift (f := g) (x := x+c) (R := localIntersection h x)
    (q.comp (shift c)) h₃ (fun i => local_row h x i)
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · apply local_ext (f := g) (x := x+c) (R := localIntersection g (x+c))
    intro i
    rw [AlgHom.comp_apply, hψ, AlgHom.comp_apply]
    exact (hφ _).trans (congrArg r (unshift c (X i)))
  · apply local_ext (f := h) (x := x) (R := localIntersection h x)
    intro i
    rw [AlgHom.comp_apply, hφ, AlgHom.comp_apply]
    have he : shift c (shift (-c) (X i)) = (X i : MvPolynomial γ K) := by
      simpa only [neg_neg] using unshift (-c) (X i)
    exact (hψ _).trans (congrArg q he)

theorem shift_multiplicity (g : γ → MvPolynomial γ K) (c x : γ → K) :
    multiplicity (fun i => shift c (g i)) x = multiplicity g (x+c) := by
  obtain ⟨e⟩ := shift_local_equiv g c x
  exact e.toLinearEquiv.finrank_eq

end AlgebraicLifting.ProjectiveEq
