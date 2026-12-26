import AlgebraicLifting.ProjectiveEq.Classical

/-! A single projective point carrying the full intersection length in every characteristic. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.ProjectiveEq

open MvPolynomial MixedVolume Projective Finset

variable {ι β K : Type} [Field K] [DecidableEq β]

def powerRows (K : Type) [Field K] (β : Type) (d : ι → ℕ) (i : ι) :
    MvPolynomial (β ⊕ ι) K := X (.inr i) ^ d i

theorem power_homogeneous (K : Type) [Field K] (τ : ι → β) (d : ι → ℕ) (i : ι) :
    BlockHomogeneous (Sum.elim id τ) (Pi.single (τ i) (d i)) (powerRows K β d i) := by
  intro j
  have h := (isWeightedHomogeneous_X K (blockWeight (Sum.elim id τ) j) (.inr i)).pow (d i)
  simpa [powerRows,Pi.single_apply,blockWeight,eq_comm] using h

variable [Fintype β] [Fintype ι]

omit [Fintype β] [Fintype ι] [DecidableEq β] in
theorem power_coordinate {τ : ι → β} {d : ι → ℕ} {x : β ⊕ ι → K}
    (hx : IsProjectiveZero τ (powerRows K β d) x) (i : ι) : x (.inr i) = 0 := by
  have he := hx.2 i
  rw [powerRows,map_pow,eval_X] at he
  exact eq_zero_of_pow_eq_zero he

theorem power_coefficient (τ : ι → β) (d : ι → ℕ) :
    multihomCoeff τ (fun i => Pi.single (τ i) (d i)) = ∏ i, d i := by
  classical
  rw [multihomCoeff_assignments,Fintype.sum_eq_single τ]
  · simp
  intro g hg
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
  split
  · exact prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _)
  rfl

theorem power_cover (K : Type) [Field K] (τ : ι → β) (d : ι → ℕ) :
    ∃ a, Covers τ (powerRows K β d) a := by
  classical
  let t := Sum.elim id τ
  refine ⟨standardForm t Sum.inl,fun x hx =>
    (standard_open (t := t) (k := Sum.inl) (fun _ => rfl) x).mpr ?_⟩
  intro j
  obtain ⟨i,hi,hn⟩ := hx.1 j
  cases i with
  | inl k =>
    change k = j at hi
    exact hi ▸ hn
  | inr i => exact (hn (power_coordinate hx i)).elim

theorem fat_point (K : Type) [Field K] [IsAlgClosed K] (τ : ι → β) (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) :
    ∃ p : IsolatedPoint τ (powerRows K β d), (∀ q, q = p) ∧
      pointLength (power_homogeneous K τ d) p = ∏ i, d i := by
  classical
  let f := powerRows K β d
  have hf := power_homogeneous K τ d
  obtain ⟨a,ha⟩ := power_cover K τ d
  let x : β ⊕ ι → K := Sum.elim (fun _ => 1) (fun _ => 0)
  have hx : IsProjectiveZero τ f x :=
    ⟨fun j => ⟨.inl j,rfl,one_ne_zero⟩,fun i => by simp [f,powerRows,x,zero_pow (hd i).ne']⟩
  let r : IsolatedRepresentative τ f :=
    ⟨(x,a),isolated_of_finite hf (ha.finite hf) hx (ha _ hx)⟩
  let p : IsolatedPoint τ f := Quotient.mk _ r
  have hu (q : IsolatedPoint τ f) : q = p := by
    have hz := zero_of_isolated hf q.out.property
    apply q.out_eq.symm.trans
    apply Quotient.sound
    change Proportional (Sum.elim id τ) q.out.val.1 x
    rintro (i|i) (k|k) hik
    · change i = k at hik
      rw [hik]
    · simp [x,power_coordinate hz]
    · simp [x,power_coordinate hz]
    · simp [x]
  have he := ha.class_equality hf {p} (fun q => mem_singleton.mpr (hu q))
  rw [sum_singleton,power_coefficient] at he
  exact ⟨p,hu,he⟩

end AlgebraicLifting.ProjectiveEq
