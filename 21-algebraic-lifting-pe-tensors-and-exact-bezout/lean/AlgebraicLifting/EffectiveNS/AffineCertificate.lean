import AlgebraicLifting.EffectiveNS.Homogeneous
import AlgebraicLifting.EffectiveNS.AffineChart
import AlgebraicLifting.Macaulay.Applications

/-! An extra affine equation removes the obstruction to a certificate
of unity. Reindex the equations and variables independently. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.EffectiveNS

open MvPolynomial Macaulay Finset

variable {α ι K : Type} [Fintype α] [Field K] [IsAlgClosed K]

theorem homogeneous_equiv {n t : ℕ} [NeZero n] (e : α ≃ Fin n) (u : ι ≃ Fin n)
    {d : α → ℕ} {f : α → MvPolynomial ι K}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hz : ∀ x : ι → K, x ≠ 0 → ∃ i, eval x (f i) ≠ 0)
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous t)
    (ht : (∑ i, (d i - 1)) + 1 ≤ t) :
    ∃ g : α → MvPolynomial ι K, (∀ i, (g i).IsHomogeneous (t - d i)) ∧
      ∑ i, g i * f i = p := by
  let F : Fin n → Form n K := fun i => rename u (f (e.symm i))
  have hF (i) : (F i).IsHomogeneous (d (e.symm i)) := (hf _).rename_isHomogeneous
  have hzero (x : Fin n → K) (hx : x ≠ 0) : ∃ i, eval x (F i) ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
    obtain ⟨i,hi⟩ := hz (x ∘ u) (Function.ne_iff.mpr ⟨u.symm k,by simpa using hk⟩)
    exact ⟨e i,by unfold F; rw [eval_rename,e.symm_apply_apply]; exact hi⟩
  have hdeg : critical (d ∘ e.symm) ≤ t := by
    delta critical
    rw [show (∑ i, ((d ∘ e.symm) i - 1)) = ∑ i, (d i - 1) from
      Equiv.sum_comp e.symm (fun i => d i - 1)]
    exact ht
  obtain ⟨g,hg,he⟩ := homogeneous (fun i => hd (e.symm i)) hF hzero
    (hp.rename_isHomogeneous (f := u)) hdeg
  refine ⟨fun i => rename u.symm (g (e i)),?_,?_⟩
  · intro i
    have hi := hg (e i)
    rw [e.symm_apply_apply] at hi
    exact hi.rename_isHomogeneous
  have h := congrArg (rename u.symm) he
  rw [map_sum,← Equiv.sum_comp e,rename_rename,Equiv.symm_comp_self,rename_id_apply] at h
  simpa only [F,map_mul,e.symm_apply_apply,rename_rename,Equiv.symm_comp_self,rename_id_apply] using h

open Projective Projective.Facet

variable [Fintype ι]

/-- For `m + 1` equations in `m` variables, with no common zero of
the prescribed top parts outside the origin, the absence of affine
zeros implies a Bézout identity with Macaulay's degree bounds. -/
theorem affine_certificate (hc : Fintype.card α = Fintype.card ι + 1)
    {d : α → ℕ} {f : α → MvPolynomial ι K}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hz : ∀ y : ι → K, y ≠ 0 → ∃ i, eval y (homogeneousComponent (d i) (f i)) ≠ 0)
    (ha : ∀ y : ι → K, ∃ i, eval y (f i) ≠ 0) :
    ∃ g : α → MvPolynomial ι K, (∀ i, (g i).totalDegree ≤ (1 + ∑ j, (d j - 1)) - d i) ∧
      ∑ i, g i * f i = 1 := by
  classical
  let F := fun i => complete (d i) (f i)
  have hF (i) : (F i).IsHomogeneous (d i) := complete_homogeneous (hf i)
  have hzero (x : Unit ⊕ ι → K) (hx : x ≠ 0) : ∃ i, eval x (F i) ≠ 0 := by
    by_contra! he
    have hn := in_affine_chart hf hz hx he
    let y := (x (.inl ()))⁻¹ • x
    have hy : y (.inl ()) = 1 := inv_mul_cancel₀ hn
    obtain ⟨i,hi⟩ := ha (freePart (label ι) Sum.inl y)
    apply hi
    rw [← eval_affine (d i) _ hy]
    change eval ((x (.inl ()))⁻¹ • x) (F i) = 0
    rw [(hF i).eval_smul,he,mul_zero]
  let D := 1 + ∑ j, (d j - 1)
  obtain ⟨g,hg,he⟩ := homogeneous_equiv (Fintype.equivOfCardEq (by simpa using hc)) (ambientEquiv ι)
    hd hF hzero (isHomogeneous_X_pow (Sum.inl ()) D) (by unfold D; rw [add_comm])
  refine ⟨fun i => dehom (label ι) Sum.inl (g i),
    fun i => (dehom_degree _).trans (hg i).totalDegree_le,?_⟩
  have hk (j : Unit) : Sum.elim id (label ι) (Sum.inl j) = j := rfl
  have h := congrArg (dehom (label ι) Sum.inl) he
  simpa only [F,map_sum,map_mul,dehom_complete,map_pow,dehom_X hk,one_pow] using h

end AlgebraicLifting.EffectiveNS
