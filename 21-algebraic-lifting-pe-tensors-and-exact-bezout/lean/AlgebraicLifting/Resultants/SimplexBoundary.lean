import AlgebraicLifting.Resultants.ResultantCriterion
import AlgebraicLifting.Projective.FacetConverse

/-! Three ternary resultants detect the entire coordinate boundary of a
pair of polynomials with simplex bounds. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Resultants
open MixedVolume MvPolynomial Intersection Projective.Facet
open scoped Pointwise

variable {K : Type} [Field K]
  {d : Fin 2 → ℕ} {P : Fin 2 → MixedVolume.Poly (Fin 2)}
  {f : Fin 2 → MvPolynomial (Fin 2) K}

def coord : (Unit ⊕ Fin 2) ≃ Fin 3 :=
  Fintype.equivOfCardEq (by simp)

def testDegrees (d : Fin 2 → ℕ) : Fin 3 → ℕ := ![d 0,d 1,1]

theorem test_positive (hd : ∀ i, 0 < d i) (j : Fin 3) : 0 < testDegrees d j := by
  fin_cases j
  · exact hd 0
  · exact hd 1
  exact Nat.one_pos

def testRows (d : Fin 2 → ℕ) (f : Fin 2 → MvPolynomial (Fin 2) K) (j : Fin 3) : Fin 3 → Form K :=
  ![rename coord (completion d f 0),rename coord (completion d f 1),X j]

theorem test_homogeneous (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex (Fin 2))
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) (j i : Fin 3) :
    (testRows d f j i).IsHomogeneous (testDegrees d i) := by
  have h (k : Fin 2) : (rename coord (completion d f k)).IsHomogeneous (d k) := by
    apply IsHomogeneous.rename_isHomogeneous
    apply IsHomogeneous.sum
    intro e he
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]
    exact total_exponent ((simplex_membership (hP k) e).mp (mem_slice.mp (hs k) e he))
  fin_cases i
  · exact h 0
  · exact h 1
  exact isHomogeneous_X _ _

def coordinateRes (hd : ∀ i, 0 < d i) (f : Fin 2 → MvPolynomial (Fin 2) K) (j : Fin 3) :=
  macaulayRes (testDegrees d) (test_positive hd) (testRows d f j)

theorem coordinateRes_iff [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex (Fin 2))
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) (j : Fin 3) :
    coordinateRes hd f j = 0 ↔
      ∃ y, y (coord.symm j) = 0 ∧ (∃ i, y i ≠ 0) ∧ ∀ i, eval y (completion d f i) = 0 := by
  rw [coordinateRes,macaulay_iff _ (test_homogeneous hP hs j)]
  constructor
  · rintro ⟨x,hx,hh⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
    refine ⟨x ∘ coord,?_,⟨coord.symm k,?_⟩,?_⟩
    · simpa [testRows] using hh 2
    · simpa using hk
    intro i
    rw [← eval_rename]
    fin_cases i
    · exact hh 0
    exact hh 1
  rintro ⟨y,hj,⟨i,hi⟩,hy⟩
  refine ⟨y ∘ coord.symm,fun e => hi (by simpa using congrFun e (coord i)),?_⟩
  intro k
  fin_cases k <;> simp [testRows,eval_rename,Function.comp_assoc,hy,hj]

theorem bernstein_iff_resultants [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex (Fin 2))
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body) :
    BernsteinCondition P f ↔ ∀ j : Fin 3, coordinateRes hd f j ≠ 0 := by
  constructor
  · intro h j hj
    obtain ⟨y,hy,hn,hz⟩ := (coordinateRes_iff hd hP hs j).mp hj
    exact (bad_iff_boundary hP hs).mpr ⟨y,⟨_,hy⟩,hn,hz⟩ h
  intro h
  by_contra ha
  obtain ⟨y,⟨i,hi⟩,hn,hz⟩ := (bad_iff_boundary hP hs).mp ha
  exact h (coord i) ((coordinateRes_iff hd hP hs _).mpr ⟨y,by simpa using hi,hn,hz⟩)

theorem count_from_resultants [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hP : ∀ i, (P i).body = (d i : ℝ) • unitSimplex (Fin 2))
    (hs : ∀ i, f i ∈ MixedVolume.slice K (P i).body)
    (hr : ∀ j, coordinateRes hd f j ≠ 0) :
    ∃ Z : Finset (Fin 2 → K), (∀ x, x ∈ Z ↔ TorusZero f x) ∧
      (∀ x ∈ Z, IsIsolatedZero f x) ∧
      (∑ x ∈ Z, MixedVolume.multiplicity f x) = d 0 * d 1 := by
  obtain ⟨Z,hz,hi,he⟩ := bernstein P f hs ((bernstein_iff_resultants hd hP hs).mpr hr)
  refine ⟨Z,hz,hi,?_⟩
  simp_rw [hP,mixedVolume_dilated_simplex,Fin.prod_univ_two] at he
  exact_mod_cast he

end AlgebraicLifting.Resultants
