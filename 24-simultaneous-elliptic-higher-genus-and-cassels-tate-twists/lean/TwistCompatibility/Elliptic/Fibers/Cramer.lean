import TwistCompatibility.Elliptic.Fibers.Uniqueness

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Submodule
open TwistCompatibility.Upstream.Frequency
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K] (D : System ι ο K)

open MvPolynomial (C X eval)
variable (I : Finset ι)

def upper := Iᶜ.filter (fun i => D.e i ≠ 0)

abbrev Free := ↥(D.upper I)

def freeCoord (t : ι → K) : D.Free I → K := fun j => t j

omit [Fintype ο] in
theorem upper_spec (j : D.Free I) : j.val ∉ I ∧ D.e j = 1 := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp j.property
  exact ⟨Finset.mem_compl.mp ha,(D.binary j.val).resolve_left hb⟩

omit [Fintype ο] in
theorem principal_fixed {t q : ι → K} (ht : ∀ j ∈ I, t j = q j) :
    D.principal I t = D.principal I q := by
  ext (i|i) (j|j) <;> simp [principal, border, idx, M, diagonal_apply, ht]

def column (t : ι → K) (j : D.Free I) : Indices ο I → MvPolynomial (D.Free I) K
  | .inl i => C (t i * D.W i j) + MvPolynomial.X j * C (D.W j i)
  | .inr a => C (D.R a j)

omit [Fintype ο] in
theorem column_eval {t q : ι → K} (ht : ∀ j ∈ I, t j = q j) (j : D.Free I) :
    eval (D.freeCoord I q) ∘ D.column I t j =
      fun i => D.border q (idx I i) (.inl j) := by
  funext i
  rcases i with i|i
  · have hij : i.val ≠ j.val := fun h => (D.upper_spec I j).1 (h ▸ i.property)
    simp [column, freeCoord, border, idx, M, hij, ht, mul_comm]
  · simp [column, border, idx]

omit [Fintype ο] in
theorem column_degree (t : ι → K) (j : D.Free I) (i : Indices ο I) :
    (D.column I t j i).totalDegree ≤ 1 := by
  open MvPolynomial in
    rcases i with i|i
    · apply (totalDegree_add _ _).trans
      exact max_le (by rw [totalDegree_C]; decide) ((totalDegree_mul _ _).trans (by simp))
    · simp [column]

def constBlock (t : ι → K) :=
  (C : K →+* MvPolynomial (D.Free I) K).mapMatrix (D.principal I t)

theorem eval_block (t : ι → K) (x : D.Free I → K) :
    (eval x).mapMatrix (D.constBlock I t) = D.principal I t := by
  ext i j
  simp [constBlock]

def system (t : ι → K) :=
  Chart.equations (D.constBlock I t) (D.column I t) (fun i => D.principal I t i i)

variable [CharP K 2]

theorem system_zero {t q : ι → K} (hr : (D.border q).rank = I.card + Fintype.card ο)
    (he : (D.principal I t).det ≠ 0)
    (ht : ∀ j ∈ I, t j = q j) (j : D.Free I) :
    eval (D.freeCoord I q) (D.system I t j) = 0 := by
  have hq : (D.border q).rank = Fintype.card (Indices ο I) := by
    rw [hr,Fintype.card_sum,Fintype.card_coe]
  have hd : D.border q (.inl j) (.inl j) = D.freeCoord I q j := by
    simp [border, M, (D.upper_spec I j).2, CharTwo.add_self_eq_zero, freeCoord, mul_comm]
  rw [system, Chart.evalEquations, eval_block, D.column_eval I ht, ← hd]
  rw [D.principal_fixed I ht] at he ⊢
  exact Chart.cramerRelation (D.border q) (idx I) (D.symmetric q) he hq (.inl j)

/-- The cleared Cramer equations have invertible Jacobian on this chart.
The principal block is constant, so derivatives of all squared terms vanish. -/
theorem fiber_bound {S : Type} [Fintype S] (g : S → ι → K) (hg : Function.Injective g)
    (hr : ∀ s, (D.border (g s)).rank = I.card + Fintype.card ο)
    (hf : ∀ s, D.feasible (g s)) (hc : ∀ s, D.Covers I (g s))
    (he : ∀ s, (D.principal I (g s)).det ≠ 0)
    (ht : ∀ s t, ∀ i ∈ I, g s i = g t i) :
    Fintype.card S ≤ (1 + 2 * Fintype.card (Indices ο I) + 1) ^ Fintype.card (D.Free I) := by
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨s⟩ := h
    apply smoothFamilyBound (D.system I (g s)) _ _ (D.freeCoord I ∘ g)
    · intro a b hab
      apply hg
      refine D.selected_unique (hc b) (hf a) (hf b) ?_ (ht a b)
      intro j hj
      by_cases h : j ∈ I
      · exact ht a b j h
      · exact congrFun hab ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr h,hj⟩⟩
    · exact fun t => D.system_zero I (hr t) (he s) (ht s t)
    · intro t
      apply Chart.jacobian
      rw [D.eval_block]
      exact he s
    · apply Chart.equationsDegree
      · intro i j
        simp [constBlock]
      · exact D.column_degree I (g s)

end TwistCompatibility.Elliptic.Phase.System
