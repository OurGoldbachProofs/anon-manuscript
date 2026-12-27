import Mathlib
import DiagonalRamseyBookDescent.DrbSmallBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {g : SmallColor} {k l t : ℕ} {X Y : Finset ℕ} {v : ℕ} {x y : ℝ}

def edgeOf (g : SmallColor) (b : Bool) (i j : ℕ) : Prop := j ≠ i ∧ g i j = b

instance edgeDecision (g : SmallColor) (b : Bool) : DecidableRel (edgeOf g b) :=
  fun i j => inferInstanceAs (Decidable (j ≠ i ∧ g i j = b))

def avoiding (g : SmallColor) (X Y : Finset ℕ) (k l t : ℕ) : Prop :=
  ¬ smallClique g true (X ∪ Y) (k+1) ∧
  ¬ smallClique g false Y (l+1) ∧ ¬ smallClique g false X (t+1)

theorem nbrEq (g : SmallColor) (v : ℕ) (b : Bool) (X : Finset ℕ) :
    X.filter (edgeOf g b v) = smallNbr g b X v := by
  ext i
  simp [smallNbr,edgeOf]
  tauto

theorem nbrPartition (g : SmallColor) (v : ℕ) (X : Finset ℕ) :
    (X.filter fun i => ¬edgeOf g false v i).erase v = smallNbr g true X v := by
  ext i
  simp [smallNbr,edgeOf]
  grind

theorem avoidRed (hg : smallSym g) (hv : v ∈ X) (h : avoiding g X Y (k+1) l t) :
    avoiding g (smallNbr g true X v) (smallNbr g true Y v) k l t := by
  refine ⟨fun h1 => h.1 (smallExtend hg (Finset.mem_union_left Y hv) (smallIncl ?_ h1)),
    fun h2 => h.2.1 (smallIncl (smallNbrSub ..) h2),
    fun h3 => h.2.2 (smallIncl (smallNbrSub ..) h3)⟩
  intro i hi
  simp only [smallNbr,Finset.mem_union,Finset.mem_filter,Finset.mem_erase] at hi ⊢
  tauto

theorem avoidBlue (hg : smallSym g) (hv : v ∈ X) (h : avoiding g X Y k l (t+1)) :
    avoiding g (smallNbr g false X v) Y k l t :=
  ⟨fun h1 => h.1 (smallIncl (Finset.union_subset_union (smallNbrSub ..) (Finset.Subset.refl Y)) h1),
    h.2.1,fun h3 => h.2.2 (smallExtend hg hv h3)⟩

theorem chooseLine (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x+y ≤ x*y) (k l : ℕ) :
    (((k+l).choose k):ℝ) ≤ x^k*y^l := by
  have xp := zero_lt_one.trans_le hx
  have yp := zero_lt_one.trans_le hy
  induction k generalizing l with
  | zero => simpa using one_le_pow₀ hy (n := l)
  | succ k ih =>
    induction l with
    | zero => simpa using one_le_pow₀ hx (n := k+1)
    | succ l j =>
      rw [Nat.succ_add, Nat.choose_succ_succ, Nat.cast_add]
      have a := ih (l+1)
      rw [Nat.succ_add] at j
      refine (add_le_add a j).trans ?_
      rw [pow_succ x, pow_succ y]
      linarith only [mul_le_mul_of_nonneg_right hxy (mul_pos (pow_pos xp k) (pow_pos yp l)).le]

theorem classicalPage (hg : smallSym g) (h : avoiding g X Y k l t)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x+y ≤ x*y) : (Y.card:ℝ) ≤ x^k*y^l := by
  have hs : Y.card < (k+l).choose k := by
    by_contra! a
    rcases smallClassical k l g hg Y a with hr | hb
    · exact h.1 (smallIncl Finset.subset_union_right hr)
    exact h.2.1 hb
  exact le_trans (by exact_mod_cast hs.le : (Y.card:ℝ) ≤ ((k+l).choose k : ℕ)) (chooseLine hx hy hxy k l)

theorem avoidInitial (h : ¬smallGood g X (k+1) (l+1)) : avoiding g X X k l l := by
  unfold avoiding
  rw [Finset.union_idempotent]
  exact ⟨fun a => h (.inl a),fun b => h (.inr b),fun b => h (.inr b)⟩

def swapped (g : SmallColor) (i j : ℕ) := !(g i j)

theorem swapSymm (hg : smallSym g) : smallSym (swapped g) := by
  intro i j
  simp only [swapped,hg i j]

theorem swapBad (h : ¬smallGood g X k l) : ¬smallGood (swapped g) X l k := by
  simpa [smallGood, smallClique, swapped, or_comm] using h

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.nbrEq
#print axioms DiagonalRamseyBookDescent.nbrPartition
#print axioms DiagonalRamseyBookDescent.avoidRed
#print axioms DiagonalRamseyBookDescent.avoidBlue
#print axioms DiagonalRamseyBookDescent.chooseLine
#print axioms DiagonalRamseyBookDescent.classicalPage
#print axioms DiagonalRamseyBookDescent.avoidInitial
#print axioms DiagonalRamseyBookDescent.swapSymm
#print axioms DiagonalRamseyBookDescent.swapBad
