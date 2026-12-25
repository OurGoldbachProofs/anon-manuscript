import AlgebraicLifting.MixedVolume.Bernstein
import AlgebraicLifting.MixedVolume.BlockExamples
import AlgebraicLifting.MixedVolume.BlockSimplex

/-! # Empty systems, absent rows and the interval normalization -/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open MvPolynomial
open scoped Pointwise

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- The Newton polytope of a polynomial with nonempty support. -/
def newtonPoly (p : MvPolynomial ι K) (hp : p.support.Nonempty) : Poly ι :=
  ⟨p.support.image Finsupp.equivFunOnFinite,hp.image _⟩

theorem torusNewton (f : ι → MvPolynomial ι K) (hn : ∀ i, (f i).support.Nonempty) :
    Finite (SimpleTorusZeros f) ∧ (Nat.card (SimpleTorusZeros f) : ℝ) ≤
      mixedVolume (fun i => hull ((f i).support.image Finsupp.equivFunOnFinite)) :=
  torusBKK (fun i => newtonPoly _ (hn i)) f fun _ =>
    mem_slice.mpr fun _ he => hull_mem (Finset.mem_image_of_mem _ he)

theorem no_simple_zero (f : ι → MvPolynomial ι K) {i : ι} (hi : f i = 0) :
    IsEmpty (Core.SimpleZeros f) ∧ IsEmpty (SimpleTorusZeros f) := by
  have h (x : Core.SimpleZeros f) : False := by
    apply x.property.2
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [hi]
  exact ⟨⟨h⟩,⟨fun x => h x.val⟩⟩

theorem empty_generators (f : ι → MvPolynomial ι K) {i : ι}
    (h : f i ∈ slice K (hull ∅)) :
    IsEmpty (Core.SimpleZeros f) ∧ IsEmpty (SimpleTorusZeros f) := by
  apply no_simple_zero f (i := i)
  apply MvPolynomial.ext
  intro e
  have he : e ∉ (f i).support := by
    intro he
    simpa [hull] using mem_slice.mp h e he
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  exact notMem_support_iff.mp he

theorem empty_system [IsEmpty ι] (f : ι → MvPolynomial ι K) (P : ι → Set (ι → ℝ)) :
    Nat.card (SimpleTorusZeros f) = 1 ∧ mixedVolume P = 1 := by
  let z : SimpleTorusZeros f := ⟨⟨0,isEmptyElim,by rw [Matrix.det_isEmpty]; exact one_ne_zero⟩,
    isEmptyElim⟩
  let h : Unique (SimpleTorusZeros f) :=
    { default := z, uniq := fun x => Subtype.ext (Subtype.ext (Subsingleton.elim _ _)) }
  have he : P = fun _ => unitSimplex ι := funext isEmptyElim
  rw [he]
  exact ⟨Nat.card_unique,mixedVolume_unitSimplex⟩

/-- One variable measures the width of the support, independently of
a common monomial factor. -/
theorem mixedVolume_interval (a d : ℕ) :
    mixedVolume (fun _ : Fin 1 => hull {fun _ : Fin 1 => a,fun _ => a+d}) = (d : ℝ) := by
  let v : Fin 1 → ℕ := fun _ => a
  let w : Fin 1 → ℕ := fun _ => d
  have he : hull {v,v+w} = {embed v} + hull {0,w} := by
    rw [← hull_shift]; simp
  change mixedVolume (fun _ : Fin 1 => hull {v,v+w}) = _
  simp_rw [he]
  rw [mixedVolume_translate (fun _ => hull {0,w}) (fun _ => embed v),
    mixedVolume_segments (fun _ => w)]
  simp [w]

end AlgebraicLifting.MixedVolume
