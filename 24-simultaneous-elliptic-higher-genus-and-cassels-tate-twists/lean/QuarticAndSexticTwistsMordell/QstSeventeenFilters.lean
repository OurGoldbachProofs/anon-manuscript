module
public import QuarticAndSexticTwistsMordell.QstSeventeenHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

def firstTwo (w : Trio) : Prop := w = (1,0,0) ∨ w = (0,1,0)
def firstThree (w : Trio) : Prop := firstTwo w ∨ w = (3,-26,0)
instance (w : Trio) : Decidable (firstTwo w) := by unfold firstTwo; infer_instance
instance (w : Trio) : Decidable (firstThree w) := by unfold firstThree; infer_instance

lemma firstTwoZero (w : Trio) (h : firstTwo w) : w.2.2 = 0 := by
  rcases h with rfl|rfl <;> rfl

lemma firstThreeZero (w : Trio) (h : firstThree w) : w.2.2 = 0 := by
  rcases h with h|rfl
  · exact firstTwoZero w h
  · rfl

lemma cFirst {w : Trio} (hn : cNorm (-9) 39 w = 1) (hz : w.2.2 = 0) : firstTwo w := by
  refine orbitFilter (cLinear (-9) 39) (cLeft _ _).injective firstTwo firstTwoZero
    (p:=11) (d:=10) (k:=1) ?_ ?_ ?_ ?_ ?_ ?_ (cAll0 w hn) hz
  all_goals decide +kernel

lemma cSecond {w : Trio} (hn : cNorm 3 9 w = 1) (hz : w.2.2 = 0) : firstThree w := by
  refine orbitFilter (cLinear 3 9) (cLeft _ _).injective firstThree firstThreeZero
    (p:=409) (d:=136) (k:=1) ?_ ?_ ?_ ?_ ?_ ?_ (cAll1 w hn) hz
  all_goals decide +kernel

lemma cThird {w : Trio} (hn : cNorm (-9) 21 w = 1) (hz : w.2.2 = 0) : firstTwo w := by
  refine orbitFilter (cLinear (-9) 21) (cLeft _ _).injective firstTwo firstTwoZero
    (p:=349) (d:=116) (k:=1) ?_ ?_ ?_ ?_ ?_ ?_ (cAll2 w hn) hz
  all_goals decide +kernel

def cTransform (w : Trio) : Trio := (w.1,w.2.1+4*w.2.2,2*w.2.1+9*w.2.2)
def cReverse (w : Trio) : Trio := (w.1,9*w.2.1-4*w.2.2,w.2.2-2*w.2.1)
def cFourthStep (w : Trio) := cTransform (cStep 5 11 (cReverse w))

lemma cInverse : Function.LeftInverse cReverse cTransform := by
  intro w
  ext <;> simp [cTransform,cReverse] <;> ring

lemma cInjective : Function.Injective cFourthStep := by
  have hi : Function.LeftInverse cTransform cReverse := by
    intro w
    ext <;> simp [cTransform,cReverse] <;> ring
  exact cInverse.injective.comp ((cLeft 5 11).injective.comp hi.injective)

lemma cChange (w : Trio) (i : ℕ) :
    cFourthStep^[i] (cTransform w) = cTransform ((cStep 5 11)^[i] w) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    unfold cFourthStep
    rw [cInverse _]

lemma cFourth {w : Trio} (hn : cNorm 5 11 w = 1)
    (hz : (cTransform w).2.2 = 0) : w = (1,0,0) := by
  have hl : tLinear cFourthStep := by
    intro a b n
    ext <;> simp [cFourthStep,cStep,cTransform,cReverse] <;> ring
  obtain ⟨i,j,he⟩ := cAll3 w hn
  have ho : ∃ i j : ℕ, cFourthStep^[i] (cTransform w) = cFourthStep^[j] (1,0,0) := by
    refine ⟨i,j,?_⟩
    rw [cChange,he,← cChange]
    rfl
  have hv : cTransform w = (1,0,0) := by
    refine orbitFilter hl cInjective (fun t => t = (1,0,0)) (by rintro t rfl; rfl)
      (p:=307) (d:=102) (k:=1) ?_ ?_ ?_ ?_ ?_ ?_ ho hz
    all_goals decide +kernel
  exact cInverse.injective (hv.trans (by decide))

end QuarticAndSexticTwistsMordell
