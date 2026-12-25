import AlgebraicLifting.Intersection.GradedBoundary
import AlgebraicLifting.Intersection.LocalSlices

/-! # An extra simplex label and the original Hilbert slices -/
noncomputable section
namespace AlgebraicLifting.Intersection.Graded
open MvPolynomial MixedVolume Finset
open scoped Pointwise

variable {ι K : Type} [Fintype ι] [Field K]
    (P : ι → MixedVolume.Poly ι)

def wide [DecidableEq ι] : Option ι → MixedVolume.Poly ι
  | none => ⟨insert 0 (univ.image fun i => Pi.single i 1), insert_nonempty _ _⟩
  | some i => P i

def extra (ι : Type) (k : ℕ) : Option ι →₀ ℕ := Finsupp.single none k

def grade (k : ℕ) (n : ι →₀ ℕ) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => j.elim k n)

@[simp] theorem grade_none (k : ℕ) (n : ι →₀ ℕ) : grade k n none = k := by simp [grade]
@[simp] theorem grade_some (k : ℕ) (n : ι →₀ ℕ) (i : ι) : grade k n (some i) = n i := by
  simp [grade]

theorem atom_formula (u : ι → ℕ) :
    atom K u = ∏ i, (X i : MvPolynomial ι K) ^ u i := by
  rw [atom, Core.term, monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp

theorem atom_const (k : ℕ) :
    atom K (fun _ : ι => k) = (∏ i : ι, (X i : MvPolynomial ι K)) ^ k := by
  rw [atom_formula, prod_pow]

theorem grade_le (b : Option ι →₀ ℕ) :
    ∃ a : ι →₀ ℕ, ∀ n ≥ a, b ≤ grade (b none) n ∧ ∀ i, 0 < n i := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => b (some i) + 1), ?_⟩
  intro n hn
  have ht (i) : b (some i) + 1 ≤ n i := by simpa using hn i
  constructor
  · intro j
    cases j with
    | none => rw [grade_none]
    | some i => rw [grade_some]; exact Nat.le_of_succ_le (ht i)
  intro i
  exact Nat.zero_lt_of_lt (ht i)

variable [DecidableEq ι]

theorem grade_sub (k : ℕ) (n : ι →₀ ℕ) (i : ι) :
    grade k n - step (some i) = grade k (n - step i) := by
  ext j
  cases j <;> simp [Finsupp.tsub_apply, step, Finsupp.single_apply]

theorem piece_grade (k : ℕ) (n : ι →₀ ℕ) :
    piece (wide P) K (grade k n) =
      space K P (blockPoly (fun _ : ι => ()) (fun _ => k)) n := by
  rw [piece, body, Fintype.sum_option, space, cell, region]
  simp only [grade_none, grade_some, wide]
  rw [← simplex_dilate]
  rfl

theorem piece_extra (k : ℕ) :
    piece (wide P) K (extra ι k) =
      MixedVolume.slice K (blockPoly (fun _ : ι => ()) (fun _ => k)) := by
  rw [piece, extra, body_single, ← simplex_dilate]
  rfl

theorem piece_point (n : Option ι →₀ ℕ) : ∃ u : ι → ℕ, embed u ∈ body (wide P) n := by
  choose v hv using fun j => (wide P j).ne
  refine ⟨∑ j, n j • v j, (Set.mem_finsetSum _ _ _).mpr
    ⟨fun j => (n j : ℝ) • embed (v j), fun {j} _ => Set.smul_mem_smul_set (hull_mem (hv j)), ?_⟩⟩
  ext i
  simp [embed, Finset.sum_apply]

/-- After a common monomial translation, any finite list of polynomials
fits its specified pieces with one common extra simplex degree. -/
theorem fit_coefficients (n : ι → Option ι →₀ ℕ) (q : ι → MvPolynomial ι K) :
    ∃ m k : ℕ, ∀ i, (∏ j : ι, (X j : MvPolynomial ι K)) ^ m * q i ∈
      piece (wide P) K (n i + extra ι k) := by
  choose v hv using fun i => piece_point P (n i)
  let m := univ.sup fun i => univ.sup (v i)
  let u : ι → ℕ := fun _ => m
  have hle (i) : v i ≤ u := fun j =>
    (le_sup (f := v i) (mem_univ j)).trans (le_sup (f := fun i => univ.sup (v i)) (mem_univ i))
  obtain ⟨k,hk⟩ := representatives_bounded (fun i => atom K (u - v i) * q i)
  refine ⟨m,k, fun i => ?_⟩
  have he : (∏ j : ι, (X j : MvPolynomial ι K)) ^ m = atom K (v i) * atom K (u - v i) := by
    rw [← atom_add, add_tsub_cancel_of_le (hle i)]
    exact (atom_const m).symm
  rw [he, mul_assoc]
  exact piece_mul _ (atom_mem K (hv i)) (by rw [piece_extra]; exact hk i)

end AlgebraicLifting.Intersection.Graded
