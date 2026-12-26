import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace LabelledIntersections

/-- Increasing times a,b,c,d. The four marks are u,v,v,v. -/
def face (a b c d u v : Nat) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ a ≤ u ∧ u ≤ c ∧ b ≤ v ∧ v ≤ d ∧
    (u = v ∨ (u < v ∧ c ≤ v))

def simplex (a b c d e u v w z : Nat) : Prop :=
  face a b c d u v ∧ face a b c e u w ∧ face a b d e v w ∧
  face a c d e v w ∧ face b c d e v w ∧
  z ≤ u ∧ (u < v → z = u) ∧ (u < w → z = u) ∧ (v < w → z = v)

theorem commonSix {s t u v w x : Nat}
    (h : s = t ∧ t = v) (i : s = u ∧ u = w) (j : t = u ∧ u = x) :
    s = t ∧ t = u ∧ u = v ∧ v = w ∧ w = x := by omega

theorem triangleExtension {a b c d u : Nat} (h : a < b ∧ b < c ∧ c < d)
    (hu : a ≤ u ∧ u ≤ c) : face a b c d u d := by
  unfold face
  omega

theorem extend {a b c d e u v : Nat} (h : face a b c d u v) (he : d < e) :
    ∃ w, simplex a b c d e u v w u := by
  unfold face at h
  by_cases h' : u = v
  · exact ⟨d, by unfold simplex face; omega⟩
  · exact ⟨v, by unfold simplex face; omega⟩

theorem translate {a b c d u v : Nat} (h : face a b c d u v) (n : Nat) :
    face (a+n) (b+n) (c+n) (d+n) (u+n) (v+n) := by
  unfold face at *
  omega

def hit (u v w : Nat) (k : Nat × Nat) : Prop :=
  (k = (u,v) ∧ u < v) ∨ (k = (u,w) ∧ u < w) ∨ (k = (v,w) ∧ v < w)

/-- Includes reverse moves and any choice of marked facet. -/
theorem samePair {a b c d e u v w z : Nat} (h : simplex a b c d e u v w z)
    {i j : Nat × Nat} (hi : hit u v w i) (hj : hit u v w j) : i = j := by
  unfold simplex face at h
  have ex : u = v ∨ v = w := by omega
  rcases ex with rfl | rfl
  · simp only [hit, Nat.lt_irrefl, and_false, false_or, or_self] at hi hj
    exact hi.1.trans hj.1.symm
  · simp only [hit, Nat.lt_irrefl, and_false, or_false, or_self] at hi hj
    exact hi.1.trans hj.1.symm

inductive Walk : (Nat × Nat) → (Nat × Nat) → Prop
  | stop (i) : Walk i i
  | step {a b c d e u v w z i j k} (h : simplex a b c d e u v w z)
      (hi : hit u v w i) (hj : hit u v w j) (tail : Walk j k) : Walk i k

theorem conserved {i j} (h : Walk i j) : i = j := by
  induction h with
  | stop => rfl
  | step h hi hj _ ih => exact (samePair h hi hj).trans ih

theorem cannotCross {a b c d A B C D u v U V : Nat}
    (h : face a b c d u v) (h' : face A B C D U V) (gap : c < A) :
    ¬ Walk (u,v) (U,V) := by
  intro hw
  have hx : u = U := congrArg Prod.fst (conserved hw)
  unfold face at *
  omega

#print axioms commonSix
#print axioms triangleExtension
#print axioms extend
#print axioms translate
#print axioms samePair
#print axioms conserved
#print axioms cannotCross
end LabelledIntersections
