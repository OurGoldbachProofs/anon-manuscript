import AlgebraicLifting.Projective.LocalLift
import AlgebraicLifting.Projective.BlockScaling

/-! # Local chart changes on products of projective spaces -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

variable {β ι K : Type} [Field K] [Fintype β] [DecidableEq β] [Fintype ι]
  {t : β ⊕ ι → β} {d : ι → β → ℕ} {f : ι → MvPolynomial (β ⊕ ι) K}
  {a b x y : β ⊕ ι → K}

/-- One equation setting the selected linear form to one in each block.
The remaining coordinates freely parametrize the affine chart. -/
def chartRows (t : β ⊕ ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (a : β ⊕ ι → K) :
    β ⊕ ι → MvPolynomial (β ⊕ ι) K :=
  Sum.elim (fun j => blockForm t a j - 1) f

theorem chart_zero (ha : ∀ j, chartSum t a x j = 1) (hz : ∀ i, eval x (f i) = 0) :
    ∀ k, eval x (chartRows t f a k) = 0 := by
  rintro (j|i)
  · change eval x (blockForm t a j - 1) = 0
    rw [map_sub, eval_blockForm, ha, map_one, sub_self]
  exact hz i

abbrev chartRing (t : β ⊕ ι → β) (f : ι → MvPolynomial (β ⊕ ι) K) (a x : β ⊕ ι → K) :=
  localIntersection (chartRows t f a) x

theorem reduced_form (t : β ⊕ ι → β) (f : ι → MvPolynomial (β ⊕ ι) K)
    (a x : β ⊕ ι → K) (j : β) :
    localReduction (chartRows t f a) x (blockForm t a j) = 1 := by
  have h : localReduction (chartRows t f a) x (blockForm t a j - 1) = 0 :=
    local_row (chartRows t f a) x (.inl j)
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- Pull back coordinates by dividing by the other linear normalization.
Its denominator is already invertible in the target local algebra. -/
theorem transition_exists (hf : ∀ i, BlockHomogeneous t (d i) (f i))
    (h : Proportional t x y) (ha : ∀ j, chartSum t a x j = 1)
    (hb : ∀ j, chartSum t b y j = 1) (hy : ∀ i, eval y (f i) = 0) :
    ∃ (φ : chartRing t f a x →ₐ[K] chartRing t f b y) (c : β → chartRing t f b y),
      Scales t c (φ.comp (localReduction (chartRows t f a) x))
        (localReduction (chartRows t f b) y) := by
  let q := localReduction (chartRows t f b) y
  obtain ⟨ρ,hρ,hu⟩ := local_residue (chart_zero hb hy)
  have hu' (j : β) : IsUnit (q (blockForm t a j)) :=
    local_unit _ (by rw [eval_blockForm]; exact proportional_open h ha hb j)
  let c (j : β) : chartRing t f b y := ↑(hu' j).unit⁻¹
  have hc (j : β) : c j * q (blockForm t a j) = 1 := (hu' j).val_inv_mul
  let ψ := aeval (R := K) (fun i => c (t i) * q (X i))
  have hs : Scales t c ψ q := fun i => aeval_X _ _
  have he : ρ.comp ψ = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,hs i,map_mul,aeval_X]
    have hc' := congrArg ρ (hc (t i))
    change ρ (c (t i)) * ρ (localReduction (chartRows t f b) y (X i)) = x i
    unfold q at hc'
    rw [map_mul,hρ,eval_blockForm,map_one] at hc'
    have he' := proportional_form h a i
    rw [ha,one_mul] at he'
    rw [hρ, eval_X, ← he', ← mul_assoc, hc', one_mul]
  have huψ (p) (hp : eval x p ≠ 0) : IsUnit (ψ p) :=
    hu _ (by rw [← AlgHom.comp_apply, he, aeval_eq_eval]; exact hp)
  have hz (k) : ψ (chartRows t f a k) = 0 := by
    cases k with
    | inl j =>
      change ψ (blockForm t a j - 1) = 0
      rw [map_sub, hs.form, hc, map_one, sub_self]
    | inr i =>
      change ψ (f i) = 0
      have hq : q (f i) = 0 := local_row (chartRows t f b) y (.inr i)
      rw [hs.homogeneous (hf i), hq, mul_zero]
  obtain ⟨φ,hφ⟩ := local_lift (R := chartRing t f b y)
    (f := chartRows t f a) (x := x) ψ huψ hz
  exact ⟨φ,c,fun i => (hφ _).trans (hs i)⟩

theorem transition_inverse {φ : chartRing t f a x →ₐ[K] chartRing t f b y}
    {ψ : chartRing t f b y →ₐ[K] chartRing t f a x}
    {c : β → chartRing t f b y} {u : β → chartRing t f a x}
    (hc : Scales t c (φ.comp (localReduction (chartRows t f a) x))
      (localReduction (chartRows t f b) y))
    (hu : Scales t u (ψ.comp (localReduction (chartRows t f b) y))
      (localReduction (chartRows t f a) x)) :
    ψ.comp φ = AlgHom.id _ _ := by
  let q := localReduction (chartRows t f a) x
  let v j := ψ (c j) * u j
  have hs : Scales t v ((ψ.comp φ).comp q) q := by
    intro i
    change ψ ((φ.comp q) (X i)) = (ψ (c (t i)) * u (t i)) * q (X i)
    unfold q
    rw [hc i, map_mul, ← AlgHom.comp_apply, hu i, mul_assoc]
  have he (j) : v j = 1 := by
    have he' := hs.form a j
    unfold q at he'
    rw [AlgHom.comp_apply, reduced_form, map_one, mul_one] at he'
    exact he'.symm
  refine local_ext (f := chartRows t f a) (x := x) (R := chartRing t f a x)
    (φ := ψ.comp φ) (ψ := AlgHom.id _ _) ?_
  intro i
  have hi := hs i
  rw [he, one_mul] at hi
  exact hi

/-- The local intersection algebras are isomorphic before any finiteness
or isolation assumption. -/
theorem chart_equiv (hf : ∀ i, BlockHomogeneous t (d i) (f i))
    (h : Proportional t x y) (ha : ∀ j, chartSum t a x j = 1)
    (hb : ∀ j, chartSum t b y j = 1) (hx : ∀ i, eval x (f i) = 0)
    (hy : ∀ i, eval y (f i) = 0) :
    Nonempty (chartRing t f a x ≃ₐ[K] chartRing t f b y) := by
  have h' : Proportional t y x := fun i k he => by rw [mul_comm, ← h i k he, mul_comm]
  obtain ⟨φ,c,hc⟩ := transition_exists hf h ha hb hy
  obtain ⟨ψ,u,hu⟩ := transition_exists hf h' hb ha hx
  exact ⟨AlgEquiv.ofAlgHom φ ψ (transition_inverse hu hc) (transition_inverse hc hu)⟩

theorem chart_transport (hf : ∀ i, BlockHomogeneous t (d i) (f i))
    (h : Proportional t x y) (ha : ∀ j, chartSum t a x j = 1)
    (hb : ∀ j, chartSum t b y j = 1)
    (hx : IsIsolatedZero (chartRows t f a) x)
    (hy : ∀ i, eval y (f i) = 0) :
    IsIsolatedZero (chartRows t f b) y ∧
      multiplicity (chartRows t f a) x = multiplicity (chartRows t f b) y := by
  obtain ⟨e⟩ := chart_equiv hf h ha hb (fun i => hx.1 (.inr i)) hy
  exact ⟨isolated_of_embedding hx (chart_zero hb hy) e.symm.toAlgHom e.symm.injective,
    e.toLinearEquiv.finrank_eq⟩

end AlgebraicLifting.Projective
