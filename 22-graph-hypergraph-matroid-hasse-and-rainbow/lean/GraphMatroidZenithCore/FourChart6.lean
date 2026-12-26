import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fChart6Data : List FRecord :=
  [(4,0,1),
   (2,0,2),
   (4,0,4),
   (4,0,6),
   (1,0,12),
   (2,0,18),
   (2,0,13),
   (1,0,10),
   (2,0,16),
   (1,1,0),
   (2,1,1),
   (1,1,2),
   (4,1,4),
   (2,1,6),
   (1,1,7),
   (4,1,8),
   (1,1,10),
   (1,2,0),
   (2,2,6),
   (4,2,7),
   (4,2,12),
   (1,2,18),
   (2,4,1),
   (2,4,6),
   (4,6,1),
   (2,6,2),
   (2,6,4),
   (1,6,3),
   (1,6,7),
   (1,6,12),
   (1,6,18),
   (4,6,8),
   (4,6,14),
   (4,6,20),
   (2,6,16),
   (1,6,22),
   (2,6,11),
   (2,6,15),
   (2,6,21),
   (4,7,0),
   (2,7,1),
   (4,7,2),
   (2,7,3),
   (2,7,7),
   (2,7,12),
   (2,7,18),
   (1,7,8),
   (2,7,14),
   (2,7,20),
   (2,7,22),
   (4,12,0),
   (4,12,2),
   (4,12,8),
   (2,18,0),
   (2,18,2),
   (2,18,8),
   (2,13,0),
   (2,13,2),
   (2,13,8),
   (4,19,0),
   (4,19,2),
   (4,19,8)]

theorem fChart6Check : fProve ![![1,0,0,1], ![0,1,1,1], ![0,1,2,4], ![0,1,4,2]] fChart6Data = true := by
  decide +kernel

variable {F : Type*} [Field F] [CharP F 2]

theorem fChart6 (t : F) (ht : t^2+t+1=0)
    (hv : fVol ![![1,0,0,1], ![0,1,1,1], ![0,1,t,t^2], ![0,1,t^2,t]] ≠ 0) : fSpan ![![1,0,0,1], ![0,1,1,1], ![0,1,t,t^2], ![0,1,t^2,t]] := by
  apply fProve_span _ _ fChart6Check t 0 0 0 ht _ _ _ hv
  · intro D
    have h2 := fAtom_prime (fValues t 0 0 0 D) Nat.prime_two
    have h4 : fAtom (fValues t 0 0 0 D) 4 = t^2 := by
      rw [show 4 = (2:ℕ)*2 by decide,fAtom_mul,h2,pow_two]
      rfl
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | exact fAtom_zero _ | exact fAtom_one _ | exact h2 | exact h4
  · intro D v hv'
    have hr : ∀ v ∈ fChart6Data, v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4 := by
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
