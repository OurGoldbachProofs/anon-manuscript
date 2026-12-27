import SerreConjectureIITrialityAndExceptional.SctClockShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Five

open scoped Fin.CommRing
variable {K : Type} [Field K]
variable (z : K)

abbrev Pair (K : Type) := Mat K × Mat K
abbrev Triple := I × I × I

def twist (k : I) (A : Pair K) : Pair K :=
  (phase z k • A.1,phase z (3*k) • A.2)

theorem twistZero (A : Pair K) : twist z 0 A = A := by simp [twist,phaseZero]

theorem twistSum (h : z ^ 5 = 1) (k l : I) (A : Pair K) :
    twist z (k+l) A = twist z k (twist z l A) := by
  simp [twist,mul_add,phaseAdd z h,smul_smul]

def center (h : z ^ 5 = 1) : Setoid (Pair K) where
  r A B := ∃ k, A = twist z k B
  iseqv := by
    refine ⟨fun A => ⟨0,(twistZero z A).symm⟩,?_,?_⟩
    · rintro a b ⟨k,rfl⟩
      exact ⟨-k,by rw [← twistSum z h,neg_add_cancel,twistZero]⟩
    · rintro a b c ⟨k,rfl⟩ ⟨l,rfl⟩
      exact ⟨k+l,(twistSum z h k l c).symm⟩

def times (h : z ^ 5 = 1) : Quotient (center z h) → Quotient (center z h) → Quotient (center z h) :=
  Quotient.map₂ (· * ·) (by
    rintro a b ⟨k,rfl⟩ c d ⟨l,rfl⟩
    exact ⟨k+l,by simp [twist,Prod.mk_mul_mk,add_mul,phaseAdd z h,
      mul_comm,smul_smul]⟩)

def lift (v : Triple) : Pair K := (mono z v.1 v.2.1 v.2.2,mono z v.1 (3*v.2.1) 0)

def image (h : z ^ 5 = 1) (v : Triple) := Quotient.mk (center z h) (lift z v)

theorem scalePhase (h : z ^ 5 = 1) (a b c k : I) :
    phase z k • mono z a b c = mono z a b (k+c) := by
  ext i j
  simp [mono,phaseAdd z h,mul_left_comm]

theorem cocycle (h : z ^ 5 = 1) (v u : Triple) :
    lift z v * lift z u = twist z (v.2.1*u.1) (lift z (v+u)) := by
  simp only [lift,Prod.mk_mul_mk,product z h,twist,scalePhase z h,Prod.fst_add,Prod.snd_add]
  congr 2 <;> ring

theorem imageAdd (h : z ^ 5 = 1) (v u : Triple) :
    times z h (image z h v) (image z h u) = image z h (v+u) :=
  Quotient.sound (show (center z h).r _ _ from ⟨_,cocycle z h v u⟩)

theorem commute (h : z ^ 5 = 1) (v u : Triple) :
    times z h (image z h v) (image z h u) = times z h (image z h u) (image z h v) := by
  rw [imageAdd,imageAdd,add_comm]

theorem specialPair (h : z ^ 5 = 1) (v : Triple) :
    (lift z v).1.det = 1 ∧ (lift z v).2.det = 1 :=
  ⟨liftSpecial z h _ _ _,liftSpecial z h _ _ _⟩

end SerreConjectureIITrialityAndExceptional.Five
