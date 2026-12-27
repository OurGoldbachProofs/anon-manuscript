import SerreConjectureIITrialityAndExceptional.SctCentralQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Five

open scoped Fin.CommRing
variable {K : Type} [Field K]
variable (z : K)

abbrev Label := Fin 4 × Fin 2 × I × I

def degrees : Fin 4 → I × I := ![(2,1),(4,2),(1,3),(3,4)]

theorem killsKernel : ∀ i, (degrees i).1 + 3*(degrees i).2 = 0 := by decide

theorem detects : ∀ i, (degrees i).1 ≠ 0 := by decide

def sumPair (i : I) (d : Fin 2) : I := i + (i + d.val + 1)

def weight (l : Label) : I :=
  let d := l.2.1
  let i := l.2.2.1
  let j := l.2.2.2
  ![sumPair i d + 3*j, -i + 3*sumPair j d,
    i - 3*sumPair j d, -sumPair i d - 3*j] l.1

def shiftBy (a : I) (l : Label) : Label :=
  (l.1,l.2.1,l.2.2.1 + a,l.2.2.2 + a)

theorem invariant (a : I) (l : Label) : weight (shiftBy a l) = weight l := by
  obtain ⟨k,d,i,j⟩ := l
  have h : (5 : I) = 0 := by decide
  fin_cases k <;> simp [weight, shiftBy, sumPair] <;> ring_nf <;> simp [h]

def act (v : Triple) (f : Label → K) (l : Label) : K :=
  phase z (v.2.1 * weight l + v.2.2 * (degrees l.1).1) * f (shiftBy (-v.1) l)

theorem actAdd (h : z ^ 5 = 1) (v u : Triple) (f : Label → K) :
    act z (v+u) f = act z v (act z u f) := by
  funext l
  simp only [act,Prod.fst_add,Prod.snd_add,invariant]
  rw [← mul_assoc,← phaseAdd z h]
  have a : shiftBy (-u.1) (shiftBy (-v.1) l) = shiftBy (-(v.1+u.1)) l := by
    simp [shiftBy,add_assoc,add_comm]
  rw [a]
  unfold shiftBy
  dsimp
  congr 2
  ring

theorem vanish (h : IsPrimitiveRoot z 5) (f : Label → K)
    (e : act z (0,0,1) f = f) : f = 0 := by
  funext l
  have a := congrFun e l
  simp [act,shiftBy] at a
  have hz : phase z (degrees l.1).1 - 1 ≠ 0 := sub_ne_zero.mpr (by
    rw [← phaseZero z]
    exact (phaseFaithful z h).ne (detects l.1))
  exact (mul_eq_zero.mp (show (phase z (degrees l.1).1 - 1) * f l = 0 by
    rw [sub_mul, a, one_mul, sub_self])).resolve_left hz

end SerreConjectureIITrialityAndExceptional.Five
