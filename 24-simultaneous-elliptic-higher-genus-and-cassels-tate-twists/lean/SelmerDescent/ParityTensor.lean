import SelmerDescent.ParityFibre
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.ParityTensor
abbrev F := ZMod 2
/-- None is degree two. The other two indices are degrees one and three. -/
abbrev Slot := Option Bool
def Vanish (a : Slot → Slot → F) : Prop :=
  ∀ i j, a (some i) (some j) + a (some i) none + a none (some j) + a none none = 0

def Same (a : Slot → Slot → F) : Prop :=
  (∀ i, a (some i) none = 0) ∧ (∀ j, a none (some j) = 0)

def Mixed (a : Slot → Slot → F) : Prop :=
  a none none = 0 ∧ ∀ i j, a (some i) (some j) = 0

lemma equal_of_sum (x y : F) (h : x+y=0) : x = y :=
  (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

lemma diagonal (a : Slot → Slot → F) (h : Vanish a) (p : Same a) (i j : Bool) :
    a (some i) (some j) = a none none := by
  apply equal_of_sum
  simpa only [p.1 i,p.2 j,add_zero] using h i j

lemma cross (a : Slot → Slot → F) (h : Vanish a) (p : Mixed a) (i j : Bool) :
    a (some i) none = a none (some j) := by
  apply equal_of_sum
  simpa only [p.1,p.2 i j,zero_add,add_zero] using h i j

def pattern (same : Bool) (i j : Slot) : F :=
  if (i.isSome == j.isSome) == same then 1 else 0

theorem classify (a : Slot → Slot → F) (h : Vanish a)
    (p : Same a ∨ Mixed a) :
    ∃ b : Bool, ∃ t : F, ∀ i j, a i j = t * pattern b i j := by
  rcases p with q|q
  · refine ⟨true,a none none,?_⟩
    rintro (_|i) (_|j) <;> simp [pattern,q.1,q.2,diagonal a h q]
  · refine ⟨false,a none (some false),?_⟩
    have e (j : Bool) : a none (some j) = a none (some false) :=
      (cross a h q false j).symm.trans (cross a h q false false)
    rintro (_|i) (_|j) <;> simp [pattern,q.1,q.2,cross a h q _ false,e]

def legal (a b c : F) := (a ≠ 0 ∨ c ≠ 0) ∧ a*c-b*b=1

lemma rank_two (a b c : F) :
    legal a b c ↔ (a=1 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=1 ∧ c=1) ∨
      (a=1 ∧ b=0 ∧ c=1) := by
  revert a b c
  unfold legal
  decide

/-- The two middle contractions are detected by the legal diagonal vectors. -/
theorem middle (x y : F) :
    (∀ a b c : F, legal a b c → a*x+c*y = 0) ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    constructor
    · simpa using h 1 1 0 ((rank_two ..).2 (by simp))
    · simpa using h 0 1 1 ((rank_two ..).2 (by simp))
  · rintro ⟨rfl,rfl⟩ a b c _
    simp

end SelmerDescent.ParityTensor
