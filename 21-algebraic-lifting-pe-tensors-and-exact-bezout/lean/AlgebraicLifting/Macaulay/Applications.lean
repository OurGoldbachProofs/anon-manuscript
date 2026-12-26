import AlgebraicLifting.Macaulay.Criterion
import AlgebraicLifting.ProjectiveEq.Classical
import AlgebraicLifting.Projective.FacetConverse

/-! Adjoining one linear equation to a projective system and reindexing to the Macaulay matrix. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial MixedVolume Projective ProjectiveEq Intersection

variable {ι K : Type} [Fintype ι] [Field K] {d : ι → ℕ}
  {f : ι → MvPolynomial (Unit ⊕ ι) K}

def ambientEquiv (ι : Type) [Fintype ι] : (Unit ⊕ ι) ≃ Fin (Fintype.card ι + 1) :=
  Fintype.equivOfCardEq (by simp [add_comm])

def augmentedDegrees (d : ι → ℕ) (i : Fin (Fintype.card ι + 1)) : ℕ :=
  Sum.elim (fun _ : Unit => 1) d ((ambientEquiv ι).symm i)

theorem augmented_positive (hd : ∀ i, 0 < d i) (i : Fin (Fintype.card ι + 1)) :
    0 < augmentedDegrees d i := by
  unfold augmentedDegrees
  cases (ambientEquiv ι).symm i with
  | inl _ => exact Nat.one_pos
  | inr j => exact hd j

def augmentedRows (f : ι → MvPolynomial (Unit ⊕ ι) K) (L : MvPolynomial (Unit ⊕ ι) K)
    (i : Fin (Fintype.card ι + 1)) : Form (Fintype.card ι + 1) K :=
  rename (ambientEquiv ι) (Sum.elim (fun _ : Unit => L) f ((ambientEquiv ι).symm i))

theorem augmented_homogeneous (hf : ∀ i, (f i).IsHomogeneous (d i))
    {L : MvPolynomial (Unit ⊕ ι) K} (hL : L.IsHomogeneous 1)
    (i : Fin (Fintype.card ι + 1)) :
    (augmentedRows f L i).IsHomogeneous (augmentedDegrees d i) := by
  apply IsHomogeneous.rename_isHomogeneous
  unfold augmentedDegrees
  cases (ambientEquiv ι).symm i with
  | inl _ => exact hL
  | inr j => exact hf j

theorem augmented_root_iff (L : MvPolynomial (Unit ⊕ ι) K) :
    (∃ x : Fin (Fintype.card ι + 1) → K, x ≠ 0 ∧ ∀ i, eval x (augmentedRows f L i) = 0) ↔
      ∃ y : Unit ⊕ ι → K, y ≠ 0 ∧ ∀ i, eval y (Sum.elim (fun _ : Unit => L) f i) = 0 := by
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
    refine ⟨x ∘ ambientEquiv ι, Function.ne_iff.mpr ⟨(ambientEquiv ι).symm k,?_⟩, ?_⟩
    · simpa using hk
    intro i
    simpa only [augmentedRows,eval_rename,Equiv.symm_apply_apply] using hz (ambientEquiv ι i)
  rintro ⟨y,hy,hz⟩
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hy
  refine ⟨y ∘ (ambientEquiv ι).symm, Function.ne_iff.mpr ⟨ambientEquiv ι k,?_⟩, ?_⟩
  · simpa using hk
  intro i
  rw [augmentedRows,eval_rename,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  exact hz _

def augmentedResultant (hd : ∀ i, 0 < d i) (f : ι → MvPolynomial (Unit ⊕ ι) K)
    (L : MvPolynomial (Unit ⊕ ι) K) : K :=
  macaulayResN (augmentedDegrees d) (augmented_positive hd) (augmentedRows f L)

variable [IsAlgClosed K]

theorem augmented_iff (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    {L : MvPolynomial (Unit ⊕ ι) K} (hL : L.IsHomogeneous 1) :
    augmentedResultant hd f L = 0 ↔
      ∃ y : Unit ⊕ ι → K, y ≠ 0 ∧ ∀ i, eval y (Sum.elim (fun _ : Unit => L) f i) = 0 := by
  rw [augmentedResultant,macaulay_iff _ (augmented_homogeneous hf hL),augmented_root_iff]

theorem covers_iff_resultant_ne_zero (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (a : Unit ⊕ ι → K) : Covers (fun _ : ι => ()) f a ↔
      augmentedResultant hd f (linearForm a) ≠ 0 := by
  rw [covers_iff_no_root,Ne,augmented_iff hd hf (linearForm_homogeneous a)]

theorem finite_iff_resultant (hd : ∀ i, 0 < d i) (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    Finite (ZeroLocus (fun _ : ι => ()) f) ↔
      ∃ a : Unit ⊕ ι → K, augmentedResultant hd f (linearForm a) ≠ 0 := by
  rw [finite_iff_chart (homogeneous_family hf)]
  exact exists_congr (covers_iff_resultant_ne_zero hd hf)

theorem projective_count_from_resultant (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {a : Unit ⊕ ι → K}
    (ha : augmentedResultant hd f (linearForm a) ≠ 0) :
    Finite (ZeroLocus (fun _ : ι => ()) f) ∧
      ∃ Z : Finset (IsolatedPoint (fun _ : ι => ()) f), (∀ p, p ∈ Z) ∧
        ∑ p ∈ Z, pointLength (homogeneous_family hf) p = ∏ i, d i := by
  have h := (finite_iff_resultant hd hf).mpr ⟨a,ha⟩
  exact ⟨h,projective_bezout_all hf h⟩

end AlgebraicLifting.Macaulay
