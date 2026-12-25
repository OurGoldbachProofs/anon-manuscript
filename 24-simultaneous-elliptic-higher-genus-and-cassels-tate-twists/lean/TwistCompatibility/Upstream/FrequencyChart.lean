import TwistCompatibility.Upstream.CramerChart
import TwistCompatibility.Upstream.RowChoice
import TwistCompatibility.Upstream.SmoothFiberBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Upstream.Frequency

namespace Pencil
open Matrix
open MvPolynomial (eval X pderiv)

variable {n m d r : ℕ} {K : Type} [Field K] (A : Pencil K n m)
variable (I : Finset (Fin m)) (P : Finset (Fin n))

abbrev Freq (K : Type) (n m : ℕ) := (Fin n → K) × (Fin m → K)
abbrev Indices (I : Finset (Fin m)) (P : Finset (Fin n)) := ↥P ⊕ Option ↥I
abbrev Free (P : Finset (Fin n)) := ↥(Pᶜ : Finset (Fin n))

def idx : Indices I P → Fin n ⊕ Option (Fin m) :=
  Sum.map Subtype.val (Option.map Subtype.val)

def border (p : Freq K n m) :=
  fromBlocks (A.M p.1) (A.C p.1 p.2).transpose (A.C p.1 p.2) 0

def block (p : Freq K n m) :=
  (A.border p).submatrix (idx I P) (idx I P)

def coord (p : Freq K n m) (j : Free P) := p.1 j

/-- The principal block is constant after freezing these two sets of coordinates. -/
theorem block_fixed {p q : Freq K n m}
    (hh : ∀ i : ↥I, p.2 i = q.2 i) (ht : ∀ i : ↥P, p.1 i = q.1 i) :
    A.block I P p = A.block I P q := by
  ext i j
  rcases i with i | (_ | i) <;> rcases j with j | (_ | j) <;>
    simp [block, border, idx, C, D, M, diagonal_apply, ht, hh, Function.swap]

def column (p : Freq K n m) (j : Free P) :
    Indices I P → MvPolynomial (Free P) K
  | .inl i => MvPolynomial.C (p.1 i * A.G i j) + X j * MvPolynomial.C (A.G j i)
  | .inr none => 1
  | .inr (some l) => MvPolynomial.C (A.B l j) * X j + MvPolynomial.C (p.2 l * A.B l j)

theorem column_eval {p q : Freq K n m}
    (hh : ∀ i : ↥I, p.2 i = q.2 i) (ht : ∀ i : ↥P, p.1 i = q.1 i) (j : Free P) :
    eval (coord P q) ∘ A.column I P p j =
      fun i => A.border q (idx I P i) (.inl j) := by
  funext i
  rcases i with i | (_ | i)
  · have hij : i.val ≠ j.val := fun h =>
      (Finset.mem_compl.mp j.property) (h ▸ i.property)
    simp [column, coord, border, idx, M, hij, ht, mul_comm]
  · simp [column, border, idx, C]
  · simp [column, coord, border, idx, C, D, hh]

theorem column_degree (p : Freq K n m) (j : Free P) (i : Indices I P) :
    (A.column I P p j i).totalDegree ≤ 1 := by
  open MvPolynomial in
    rcases i with i | (_ | i)
    · apply (totalDegree_add _ _).trans
      exact max_le (by rw [totalDegree_C]; decide) ((totalDegree_mul _ _).trans (by simp))
    · simp [column]
    · apply (totalDegree_add _ _).trans
      exact max_le ((totalDegree_mul _ _).trans (by simp)) (by rw [totalDegree_C]; decide)

def polyBlock (p : Freq K n m) :=
  (MvPolynomial.C : K →+* MvPolynomial (Free P) K).mapMatrix (A.block I P p)

theorem eval_block (p : Freq K n m) (x : Free P → K) :
    (eval x).mapMatrix (A.polyBlock I P p) = A.block I P p := by
  ext i j
  simp [polyBlock]

def system (p : Freq K n m) :=
  Chart.equations (A.polyBlock I P p) (A.column I P p) (fun i => A.block I P p i i)

variable [CharP K 2]

theorem system_zero {p q : Freq K n m} (hq : A.inStratum d r q)
    (hi : I.card = d) (hp : P.card = d+r+1) (he : (A.block I P p).det ≠ 0)
    (hh : ∀ i : ↥I, p.2 i = q.2 i) (ht : ∀ i : ↥P, p.1 i = q.1 i) (j : Free P) :
    eval (coord P q) (A.system I P p j) = 0 := by
  have eq := A.block_fixed I P hh ht
  have hT : (A.border q).transpose = A.border q := by
    simp [border, M, fromBlocks_transpose, add_comm]
  have hr : (A.border q).rank = Fintype.card (Indices I P) := by
    rw [show (A.border q).rank = 2 * (d+1) + r from hq.2.1]
    simp [Indices, hp, hi]
    omega
  have hd : A.border q (.inl j) (.inl j) = coord P q j := by
    simp [border, M, mul_comm, CharTwo.add_self_eq_zero, coord]
  rw [system, Chart.evalEquations, eval_block, A.column_eval I P hh ht, ← hd]
  rw [eq] at he ⊢
  exact Chart.cramerRelation (A.border q) (idx I P) hT he hr (.inl j)

/-- Fixing the selected coefficients and the top pivot coordinates leaves only
nonsingular zeros. This includes the empty system. -/
theorem fiber_bound {S : Type} [Fintype S] (g : S → Freq K n m) (hg : Function.Injective g)
    (hi : I.card = d) (hp : P.card = d+r+1)
    (hstr : ∀ s, A.inStratum d r (g s)) (hsel : ∀ s, A.Selected (g s) I)
    (he : ∀ s, (A.block I P (g s)).det ≠ 0)
    (hh : ∀ s t, ∀ i : ↥I, (g s).2 i = (g t).2 i)
    (ht : ∀ s t, ∀ i : ↥P, (g s).1 i = (g t).1 i) :
    Fintype.card S ≤ (1 + 2 * Fintype.card (Indices I P) + 1) ^ Fintype.card (Free P) := by
  cases isEmpty_or_nonempty S with
  | inl h => simp
  | inr h =>
    obtain ⟨s⟩ := h
    apply smoothFamilyBound (A.system I P (g s)) _ _ (coord P ∘ g)
    · intro a b hab
      apply hg
      apply A.selected_unique (hstr a) (hstr b) hi (hsel a) _ (hh a b)
      funext i
      by_cases h : i ∈ P
      · exact ht a b ⟨i,h⟩
      · exact congrFun hab (⟨i, Finset.mem_compl.mpr h⟩ : Free P)
    · exact fun t => A.system_zero I P (hstr t) hi hp (he s) (hh s t) (ht s t)
    · intro t
      apply Chart.jacobian
      rw [eval_block]
      exact he s
    · apply Chart.equationsDegree
      · intro i j
        simp [polyBlock]
      · exact A.column_degree I P (g s)

end Pencil
end TwistCompatibility.Upstream.Frequency
