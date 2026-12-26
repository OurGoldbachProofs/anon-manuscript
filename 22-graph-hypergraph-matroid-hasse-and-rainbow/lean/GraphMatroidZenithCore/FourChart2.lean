import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fChart2Data : List FRecord :=
  [(1,6,0),
   (4,6,1),
   (4,6,2),
   (4,6,4),
   (4,6,3),
   (1,6,5),
   (1,6,6),
   (1,6,18),
   (2,6,13),
   (1,6,19),
   (4,6,8),
   (4,6,10),
   (2,6,14),
   (4,6,16),
   (1,6,22),
   (1,6,9),
   (1,6,11),
   (4,6,15),
   (1,6,21),
   (1,7,0),
   (1,7,1),
   (4,7,3),
   (1,7,6),
   (4,7,7),
   (2,7,12),
   (1,7,13),
   (4,7,8),
   (4,7,10),
   (2,7,14),
   (2,7,20),
   (1,7,16),
   (2,7,22),
   (4,12,0),
   (2,12,4),
   (2,12,5),
   (1,12,6),
   (4,12,7),
   (4,12,12),
   (2,12,18),
   (2,12,13),
   (2,12,8),
   (1,12,10),
   (2,12,20),
   (1,12,9),
   (1,12,11),
   (2,12,21),
   (1,18,0),
   (2,18,2),
   (1,18,4),
   (1,18,3),
   (2,18,5),
   (2,18,18),
   (2,18,10),
   (1,13,0),
   (2,13,1),
   (1,13,4),
   (1,13,3),
   (2,13,18),
   (2,13,10),
   (2,19,0),
   (1,19,4),
   (1,19,3),
   (4,19,12),
   (4,19,8),
   (1,8,0),
   (2,8,1),
   (2,8,2),
   (1,8,4),
   (1,8,3),
   (2,8,5),
   (2,8,6),
   (2,8,7),
   (2,8,12),
   (2,8,18),
   (2,8,13),
   (2,8,19),
   (2,10,0),
   (2,10,4),
   (2,10,3)]

theorem fChart2Check : fProve ![![1,0,0,0], ![0,1,1,1], ![1,1,2,4], ![7,1,4,2]] fChart2Data = true := by
  decide +kernel

variable {F : Type*} [Field F] [CharP F 2]

theorem fChart2 (t z : F) (ht : t^2+t+1=0)
    (hv : fVol ![![1,0,0,0], ![0,1,1,1], ![1,1,t,t^2], ![z,1,t^2,t]] ≠ 0) : fSpan ![![1,0,0,0], ![0,1,1,1], ![1,1,t,t^2], ![z,1,t^2,t]] := by
  apply fProve_span _ _ fChart2Check t 0 0 z ht _ _ _ hv
  · intro D
    have h2 := fAtom_prime (fValues t 0 0 z D) Nat.prime_two
    have h4 : fAtom (fValues t 0 0 z D) 4 = t^2 := by
      rw [show 4 = (2:ℕ)*2 by decide,fAtom_mul,h2,pow_two]
      rfl
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | exact fAtom_zero _ | exact fAtom_one _ | exact h2 | exact h4 |
        (unfold fLift; rw [fAtom_prime _ (by decide)]; rfl)
  · intro D v hv'
    have hr : ∀ v ∈ fChart2Data, v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4 := by
      decide +kernel
    rcases hr v hv' with h | h | h
    · rw [h,fAtom_one,fAtom_one]
    · rw [h]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,show 4 = (2:ℕ)*2 by decide, fAtom_mul]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl

end GraphMatroidZenith
