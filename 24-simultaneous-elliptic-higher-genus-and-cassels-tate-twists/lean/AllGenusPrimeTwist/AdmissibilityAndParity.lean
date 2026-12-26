import AllGenusPrimeTwist.OneSurplus
import AllGenusPrimeTwist.DescentBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Eight real and dyadic choices. Rows marked none are fixed at every label. -/
namespace AllGenusPrimeTwist.Local
open AllGenusPrimeTwist.Block
open Matrix

abbrev Branch := Bool × Fin 4
abbrev Index (g m : ℕ) := Fin (2*g*(m+2))

structure Tag (m : ℕ) where
  branch : Branch
  flips : Finset (Fin m)

structure Model (g m : ℕ) where
  rowPlace : Index g m → Option (Fin m)
  base : Branch → Matrix (Index g m) (Index g m) F
  delta : Branch → Matrix (Index g m) (Index g m) F
  fixedRows : ∀ b i, rowPlace i = none → delta b i = 0

variable {g m : ℕ}

def tag (b : Branch) (T : Finset (Option (Fin m))) : Tag m :=
  ⟨b, Finset.univ.filter fun i => some i ∈ T⟩

def labels (a : Tag m) := a.flips.image some

def matrix (M : Model g m) (a : Tag m) :=
  atLabel M.rowPlace (M.base a.branch) (M.delta a.branch) (labels a)

theorem tagged (M : Model g m) (b : Branch) (T : Finset (Option (Fin m))) :
    matrix M (tag b T) = atLabel M.rowPlace (M.base b) (M.delta b) T := by
  ext i j
  cases h : M.rowPlace i with
  | none =>
    have e := M.fixedRows b i h
    have eh : M.delta b i j = 0 := congrFun e j
    by_cases hn : (none : Option (Fin m)) ∈ T <;>
      simp [matrix,tag,atLabel,rows,labels,Finset.piecewise,h,hn,eh]
  | some p =>
    by_cases hp : some p ∈ T <;>
      simp [matrix,tag,atLabel,rows,labels,Finset.piecewise,h,hp]

def certified (M : Model g m) (r : ℕ) : Prop :=
  if r = 0 then ∃ b U, coeff M.rowPlace (M.base b) (M.delta b) U ≠ 0
  else ∃ b j u T, oneCoeff M.rowPlace (M.base b) (M.delta b) j u T ≠ 0

theorem exact_test (M : Model g m) (r : ℕ) (hr : r ≤ 1) :
    certified M r ↔ ∃ a, nullity (matrix M a) = r := by
  have hs : (∃ b T, nullity (atLabel M.rowPlace (M.base b) (M.delta b) T) = r) ↔
      ∃ a, nullity (matrix M a) = r := by
    constructor
    · rintro ⟨b,T,h⟩
      exact ⟨tag b T, by rwa [tagged]⟩
    rintro ⟨a,h⟩
    exact ⟨a.branch,labels a,h⟩
  rw [← hs]
  interval_cases r
  · simp only [certified, ↓reduceIte, admissible]
  simp only [certified, Nat.one_ne_zero, ↓reduceIte, admissible_one]

def signed (a : Tag m) (q : ℕ) : ℤ := if a.branch.1 then -(q : ℤ) else q

def inClass (N : ℕ) (p : Fin m → ℕ) (a : Tag m) (q : ℕ) : Prop :=
  q.Prime ∧ Nat.Coprime q (2*N) ∧
  signed a q % 8 = (2 * (a.branch.2.val : ℤ) + 1) ∧
  ∀ i, i ∈ a.flips ↔ ¬ IsSquare ((signed a q : ℤ) : ZMod (p i))

def reverseSign (a : Tag m) : Tag m := ⟨(!a.branch.1,a.branch.2),a.flips⟩

theorem reverse_twice (a : Tag m) : reverseSign (reverseSign a) = a := by
  cases a
  simp [reverseSign]

def root (g : ℕ) (w : ℤ) (negative : Bool) : ℤ :=
  if negative then (-1)^g * w else w

theorem sign_change (g : ℕ) (w : ℤ) (a : Tag m) :
    root g w (reverseSign a).branch.1 = (-1)^g * root g w a.branch.1 := by
  simp only [root, reverseSign]
  by_cases h : a.branch.1 = true
  · simp [h]
    rw [← mul_assoc, ← mul_pow]
    simp
  simp [Bool.eq_false_iff.mpr h]

theorem even_sign (hg : Even g) (w : ℤ) (a : Tag m) :
    root g w (reverseSign a).branch.1 = root g w a.branch.1 := by
  rw [sign_change,hg.neg_one_pow,one_mul]

theorem odd_sign (hg : Odd g) (w : ℤ) (a : Tag m) :
    root g w (reverseSign a).branch.1 = -root g w a.branch.1 := by
  rw [sign_change,hg.neg_one_pow,neg_one_mul]

theorem one_switch (s t : ℕ) (hl : s ≤ t + 1) (hu : t ≤ s + 1)
    (hp : (s+t)%2 = 1) (hz : s = 0) : t = 1 := by omega

theorem parity_gap : (0+3)%2 = 1 ∧ 3 ≤ 0+3 ∧ (3 : ℕ) ≠ 1 := by decide

end AllGenusPrimeTwist.Local
