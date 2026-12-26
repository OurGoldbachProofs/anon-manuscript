import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fChart3Data : List FRecord :=
  [(1,6,0),
   (4,6,4),
   (2,6,3),
   (4,6,5),
   (4,6,6),
   (2,6,7),
   (2,6,12),
   (4,6,18),
   (2,6,13),
   (1,6,19),
   (2,6,14),
   (1,6,16),
   (4,6,22),
   (2,6,9),
   (2,6,11),
   (2,6,21),
   (1,7,0),
   (2,7,2),
   (4,7,4),
   (2,7,3),
   (1,7,6),
   (1,7,7),
   (4,7,12),
   (4,7,18),
   (4,7,13),
   (4,7,8),
   (4,7,10),
   (1,7,14),
   (1,7,20),
   (4,7,22),
   (4,12,0),
   (1,12,2),
   (4,12,4),
   (1,12,3),
   (4,12,5),
   (1,12,6),
   (1,12,7),
   (4,12,12),
   (1,12,13),
   (1,12,19),
   (4,12,8),
   (4,12,14),
   (1,12,20),
   (4,12,16),
   (4,12,22),
   (2,12,9),
   (2,12,11),
   (2,12,21),
   (2,18,0),
   (2,18,2),
   (2,18,4),
   (2,18,3),
   (2,18,5),
   (4,18,6),
   (1,18,18),
   (4,18,13),
   (2,18,10),
   (4,13,0),
   (1,13,4),
   (1,13,3),
   (2,13,12),
   (2,13,8),
   (4,19,0),
   (4,19,12),
   (4,19,8)]

theorem fChart3Check : fProve ![![1,0,0,0], ![0,1,1,1], ![0,1,2,4], ![1,1,4,2]] fChart3Data = true := by
  decide +kernel

variable {F : Type*} [Field F] [CharP F 2]

theorem fChart3 (t : F) (ht : t^2+t+1=0)
    (hv : fVol ![![1,0,0,0], ![0,1,1,1], ![0,1,t,t^2], ![1,1,t^2,t]] ≠ 0) : fSpan ![![1,0,0,0], ![0,1,1,1], ![0,1,t,t^2], ![1,1,t^2,t]] := by
  apply fProve_span _ _ fChart3Check t 0 0 0 ht _ _ _ hv
  · intro D
    have h2 := fAtom_prime (fValues t 0 0 0 D) Nat.prime_two
    have h4 : fAtom (fValues t 0 0 0 D) 4 = t^2 := by
      rw [show 4 = (2:ℕ)*2 by decide,fAtom_mul,h2,pow_two]
      rfl
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | exact fAtom_zero _ | exact fAtom_one _ | exact h2 | exact h4
  · intro D v hv'
    have hr : ∀ v ∈ fChart3Data, v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4 := by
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
