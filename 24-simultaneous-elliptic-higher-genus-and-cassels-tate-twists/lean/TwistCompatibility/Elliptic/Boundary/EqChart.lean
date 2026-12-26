import TwistCompatibility.Elliptic.Boundary.EqRows

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine.Family
open Matrix
open MvPolynomial (eval X)
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] {n m g l d r : ℕ}
  (A : Family K n m g l) (I : Finset (Fin m)) (P : Finset (Fin n))

abbrev Idx (g : ℕ) (I : Finset (Fin m)) (P : Finset (Fin n)) := ↥P ⊕ (Fin g ⊕ ↥I)

def embed : Idx g I P → Fin n ⊕ (Fin g ⊕ Fin m) :=
  Sum.map Subtype.val (rows I)

def block (p : Freq K n m) :=
  (A.border p).submatrix (embed I P) (embed I P)

theorem symmetric (p : Freq K n m) : (A.border p)ᵀ = A.border p := by
  simp [border,M,fromBlocks_transpose,Tangent.upper_transpose]

theorem principal {p : Freq K n m} (hp : A.stratum d r p) (hi : I.card = d)
    (hs : A.selected p I) :
    ∃ P : Finset (Fin n), P.card = g + d + r ∧ (A.block I P p).det ≠ 0 := by
  obtain ⟨Q,hli,hsp⟩ := Pencil.extendLower (A.M p.1) (A.C p) (rows I)
    (rows_inj I) hs (by simpa [hi] using hp.1)
  refine ⟨Q,?_,Pencil.principal_of_basis _ (A.symmetric p) (embed I Q) hli hsp⟩
  have hcard : (A.border p).rank = Fintype.card (Idx g I Q) := by
    rw [border,rank_eq_finrank_span_row,← hsp]
    exact finrank_span_eq_card hli
  rw [hp.2.1] at hcard
  simp [hi,Idx] at hcard
  omega

/-- Freezing the pivot frequencies and the principal coordinates of t
makes the whole principal block constant. -/
theorem fixed_block {p q : Freq K n m}
    (hw : ∀ i : ↥I, p.2 i = q.2 i) (ht : ∀ i : ↥P, p.1 i = q.1 i) :
    A.block I P p = A.block I P q := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [block,border,embed,rows,C,D,M,Tangent.upper,phase,diagonal_apply,ht,hw]

def column (p : Freq K n m) (j : Pencil.Free P) :
    Idx g I P → MvPolynomial (Pencil.Free P) K
  | .inl i => MvPolynomial.C (p.1 i * A.G i j + (A.Lᵀ * A.H) i j + (A.Lᵀ * A.H) j i)
      + X j * MvPolynomial.C (A.G j i)
  | .inr (.inl k) => MvPolynomial.C (A.Y k j)
  | .inr (.inr k) => MvPolynomial.C (A.N k j) * X j +
      MvPolynomial.C (p.2 k * A.B k j + A.U k j)

theorem column_eval {p q : Freq K n m}
    (hw : ∀ i : ↥I, p.2 i = q.2 i) (ht : ∀ i : ↥P, p.1 i = q.1 i) (j : Pencil.Free P) :
    eval (Pencil.coord P q) ∘ A.column I P p j =
      fun i => A.border q (embed I P i) (.inl j) := by
  funext i
  have hij (a : ↥P) : a.val ≠ j.val := fun h =>
    (Finset.mem_compl.mp j.property) (h ▸ a.property)
  rcases i with i | (i | i)
  · simp [column,Pencil.coord,border,embed,M,Tangent.upper,phase,hij,ht,-transpose_mul]
    ring
  · simp [column,border,embed,rows,C]
  · simp [column,Pencil.coord,border,embed,rows,C,D,hw,diagonal_mul,mul_diagonal]
    ring

theorem column_degree (p : Freq K n m) (j : Pencil.Free P) (i : Idx g I P) :
    (A.column I P p j i).totalDegree ≤ 1 := by
  open MvPolynomial in
    rcases i with i | (k | k)
    · apply (totalDegree_add _ _).trans
      exact max_le (by rw [totalDegree_C]; decide) ((totalDegree_mul _ _).trans (by simp))
    · simp [column]
    · apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (by simp)) (by rw [totalDegree_C]; decide)

def constants (p : Freq K n m) :=
  (MvPolynomial.C : K →+* MvPolynomial (Pencil.Free P) K).mapMatrix (A.block I P p)

theorem eval_constants (p : Freq K n m) (x : Pencil.Free P → K) :
    (eval x).mapMatrix (A.constants I P p) = A.block I P p := by
  ext i j
  simp [constants]

def system (p : Freq K n m) :=
  Chart.equations (A.constants I P p) (A.column I P p) (fun i => A.block I P p i i)

variable [CharP K 2]

theorem system_zero {p q : Freq K n m} (hq : A.stratum d r q)
    (hi : I.card = d) (hp : P.card = g+d+r) (he : (A.block I P p).det ≠ 0)
    (hw : ∀ i : ↥I, p.2 i = q.2 i) (ht : ∀ i : ↥P, p.1 i = q.1 i) (j : Pencil.Free P) :
    eval (Pencil.coord P q) (A.system I P p j) = 0 := by
  have eq := A.fixed_block I P hw ht
  have hr : (A.border q).rank = Fintype.card (Idx g I P) := by
    rw [hq.2.1]
    simp [Idx,hp,hi]
    omega
  have hd : A.border q (.inl j) (.inl j) = Pencil.coord P q j :=
    Tangent.diagonal_entry A.G A.L A.H q.1 j
  rw [system,Chart.evalEquations,eval_constants,A.column_eval I P hw ht,← hd]
  rw [eq] at he ⊢
  exact Chart.cramerRelation (A.border q) (embed I P) (A.symmetric q) he hr (.inl j)

/-- The free coordinates of t are nonsingular isolated zeros. Their
number is bounded using formal series deformation and a monomial count. -/
theorem isolated {S : Type} [Fintype S] (f : S → Freq K n m) (hf : Function.Injective f)
    (hi : I.card = d) (hp : P.card = g+d+r)
    (hstr : ∀ s, A.stratum d r (f s)) (hsel : ∀ s, A.selected (f s) I)
    (he : ∀ s, (A.block I P (f s)).det ≠ 0)
    (hw : ∀ s t, ∀ i : ↥I, (f s).2 i = (f t).2 i)
    (ht : ∀ s t, ∀ i : ↥P, (f s).1 i = (f t).1 i) :
    Fintype.card S ≤ (1 + 2 * Fintype.card (Idx g I P) + 1) ^ Fintype.card (Pencil.Free P) := by
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨s⟩ := h
    apply smoothFamilyBound (A.system I P (f s)) _ _ (Pencil.coord P ∘ f)
    · intro a b hab
      apply hf
      apply A.unique (hstr a) (hstr b) hi (hsel a) _ (hw a b)
      funext i
      by_cases h : i ∈ P
      · exact ht a b ⟨i,h⟩
      · exact congrFun hab (⟨i, Finset.mem_compl.mpr h⟩ : Pencil.Free P)
    · exact fun t => A.system_zero I P (hstr t) hi hp (he s) (hw s t) (ht s t)
    · intro t
      apply Chart.jacobian
      rw [eval_constants]
      exact he s
    · apply Chart.equationsDegree
      · intro i j
        simp [constants]
      · exact A.column_degree I P (f s)

end TwistCompatibility.Elliptic.Boundary.EqNine.Family
