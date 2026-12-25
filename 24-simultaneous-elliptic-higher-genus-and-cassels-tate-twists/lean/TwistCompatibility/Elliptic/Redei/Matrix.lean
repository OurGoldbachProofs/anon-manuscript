import TwistCompatibility.Elliptic.Redei.Arithmetic

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]

/-- Supplementary character at 2 on odd prime discriminants. -/
def kronecker (x : ℤ) : Bit := if x % 8 = 3 ∨ x % 8 = 5 then 1 else 0

theorem at_two_star (p : ℕ) : kronecker (star p) = two p := by
  unfold kronecker star two
  split_ifs <;> first | rfl | omega

def entry (p : ℕ) (d : ℤ) := if p = 2 then kronecker d else symbol d p

variable [DecidableEq ι]

/-- Row primes, column prime discriminants, diagonal given by zero row sums. -/
def matrix (p : ι → ℕ) (d : ι → ℤ) : Matrix ι ι Bit :=
  Matrix.of fun i j =>
    if j = i then ∑ k, if k = i then 0 else entry (p i) (d k)
    else entry (p i) (d j)

theorem matrix_zero (p : ι → ℕ) (d : ι → ℤ) (i : ι) :
    ∑ j, matrix p d i j = 0 := by
  let F := fun j => if j = i then 0 else entry (p i) (d j)
  have h (j : ι) : matrix p d i j = (if j = i then ∑ k, F k else 0) + F j := by
    by_cases e : j = i <;> simp [matrix,F,e]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i)]
  exact CharTwo.add_self_eq_zero _

theorem complete_eq (p : Option ι → ℕ) (d : Option ι → ℤ)
    (C : ι → Option ι → Bit)
    (he : ∀ i j, matrix p d i (some j) = C j i) : matrix p d = complete C := by
  ext i (_|j)
  · have h := matrix_zero p d i
    rw [Fintype.sum_option] at h
    simp_rw [he] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  · exact he i j

def primeRows (p : ι → ℕ) (q : ℕ) := withFixed p q

def primeCols (p : ι → ℕ) (q : ℕ) := withFixed (fun i => star (p i)) (star q)

def extraRows (p : ι → ℕ) (q : ℕ) := withFixed (withFixed p 2) q

def extraCols (p : ι → ℕ) (q : ℕ) (δ : ℤ) :=
  withFixed (withFixed (fun i => star (p i)) δ) (star q)

def assignment (p : ι → ℕ) (l : Label) (q : ℕ) := fun i => symbol (signed l q) (p i)

variable (p : ι → ℕ) (l : Label) (D : Fin 8) {q : ℕ} [Fact q.Prime]
    (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2) (hn : ∀ i, p i ≠ q)
    (hq : q ≠ 2) (hr : q % 8 = qResidue l)

include hp ho hn hq hr in
theorem odd_matrix (hD : delta D l = 1) :
    matrix (primeRows p q) (primeCols p q) =
      complete (fun i => oddColumn p D l i (assignment p l q i)) := by
  apply complete_eq
  rintro (_|j) i
  · let : Fact (p i).Prime := ⟨hp i⟩
    simp only [matrix,of_apply,primeRows,primeCols,withFixed,
      Option.some_ne_none,↓reduceIte,entry,hq,oddColumn,assignment]
    rw [star_reciprocity (ho i) hq,row_reciprocity l (ho i) (hn i)]
  · let : Fact (p i).Prime := ⟨hp i⟩
    by_cases h : j = i
    · subst j
      simp [matrix,primeRows,primeCols,withFixed,entry,ho,oddColumn,oddEntry,hD,
        assignment,column_reciprocity l (ho i) hq (hn i) hr, add_comm]
    · simp [matrix,primeRows,primeCols,withFixed,entry,ho,oddColumn,oddEntry,h,Ne.symm h]

include hp ho hn hq hr in
theorem even_matrix (hD : delta D l ≠ 1) :
    matrix (extraRows p q) (extraCols p q (delta D l)) =
      complete (withFixed (fun i => extended p D l i (assignment p l q i)) (dyadic p D l)) := by
  apply complete_eq
  rintro (_|_|j) (_|i)
  · have hodd := Nat.Prime.odd_of_ne_two (@Fact.out q.Prime _) hq
    simp [matrix,extraRows,extraCols,withFixed,entry,hq,dyadic,atNew_eq D l hodd hr hD]
  · let : Fact (p i).Prime := ⟨hp i⟩
    simp [matrix,extraRows,extraCols,withFixed,entry,hq,extended,assignment,
      star_reciprocity (ho i) hq,row_reciprocity l (ho i) (hn i)]
  · have h : two q = two (qResidue l) := by simp [two,← hr]
    simp [matrix,extraRows,extraCols,withFixed,entry,dyadic,diagTwo,at_two_star,h,add_comm]
  · simp [matrix,extraRows,extraCols,withFixed,entry,extended,at_two_star]
  · simp [matrix,extraRows,extraCols,withFixed,entry,ho,dyadic]
  · let : Fact (p i).Prime := ⟨hp i⟩
    by_cases h : j = i
    · subst j
      simp [matrix,extraRows,extraCols,withFixed,entry,ho,extended,oddEntry,hD,assignment,
        column_reciprocity l (ho i) hq (hn i) hr]
      abel
    · simp [matrix,extraRows,extraCols,withFixed,entry,ho,extended,oddEntry,h,Ne.symm h]

end TwistCompatibility.Elliptic.Redei
