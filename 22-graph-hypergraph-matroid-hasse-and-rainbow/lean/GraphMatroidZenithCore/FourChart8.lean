import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fChart8Data : List FRecord :=
  [(2,0,0),
   (1,0,2),
   (4,0,3),
   (1,0,5),
   (1,0,7),
   (1,0,12),
   (1,0,18),
   (2,0,13),
   (1,0,19),
   (4,0,10),
   (2,0,14),
   (4,0,20),
   (4,0,16),
   (1,0,22),
   (4,0,9),
   (1,1,0),
   (1,1,5),
   (4,1,6),
   (1,1,12),
   (2,1,18),
   (1,1,19),
   (2,1,8),
   (1,1,14),
   (2,1,20),
   (1,1,16),
   (2,1,22),
   (4,1,9),
   (2,1,21),
   (4,2,0),
   (1,2,1),
   (1,2,2),
   (2,2,3),
   (1,2,5),
   (2,2,6),
   (2,2,7),
   (1,2,12),
   (1,2,18),
   (4,2,13),
   (1,2,19),
   (2,2,10),
   (1,2,20),
   (1,2,16),
   (2,2,22),
   (1,2,11),
   (4,2,15),
   (2,2,21),
   (2,4,0),
   (1,4,1),
   (4,4,4),
   (1,4,3),
   (4,4,6),
   (2,4,7),
   (4,4,18),
   (4,4,19),
   (1,4,8),
   (4,4,10),
   (2,4,14),
   (4,4,20),
   (4,4,16),
   (1,3,1),
   (2,3,4),
   (2,3,7),
   (2,3,12),
   (2,3,18),
   (1,3,13),
   (2,3,8),
   (2,3,10),
   (1,3,14),
   (2,3,20),
   (2,3,16),
   (2,3,22),
   (2,5,0),
   (4,5,1),
   (2,5,12),
   (4,5,18),
   (1,5,13),
   (2,5,8),
   (2,5,10),
   (1,6,0),
   (4,6,1),
   (2,6,4),
   (4,6,3),
   (1,6,12),
   (2,6,13),
   (4,6,19),
   (2,6,10),
   (1,7,0),
   (4,7,1),
   (2,7,2),
   (1,7,4),
   (1,7,3),
   (4,7,6),
   (1,7,12),
   (1,7,18),
   (4,7,13),
   (4,12,0),
   (2,12,3),
   (4,12,6),
   (1,12,18),
   (2,12,13),
   (1,18,0),
   (1,18,1),
   (1,18,2),
   (2,18,4),
   (4,18,6),
   (2,18,7),
   (1,13,0),
   (4,13,1),
   (4,13,4),
   (4,13,3),
   (4,13,6),
   (2,13,7),
   (2,19,0),
   (2,19,4),
   (2,19,3),
   (1,8,1),
   (1,8,6)]

theorem fChart8Check : fProve ![![1,1,1,1], ![1,1,1,3], ![1,2,4,0], ![1,4,2,0]] fChart8Data = true := by
  decide +kernel

variable {F : Type*} [Field F] [CharP F 2]

theorem fChart8 (t x : F) (ht : t^2+t+1=0)
    (hv : fVol ![![1,1,1,1], ![1,1,1,x], ![1,t,t^2,0], ![1,t^2,t,0]] ≠ 0) : fSpan ![![1,1,1,1], ![1,1,1,x], ![1,t,t^2,0], ![1,t^2,t,0]] := by
  apply fProve_span _ _ fChart8Check t x 0 0 ht _ _ _ hv
  · intro D
    have h2 := fAtom_prime (fValues t x 0 0 D) Nat.prime_two
    have h4 : fAtom (fValues t x 0 0 D) 4 = t^2 := by
      rw [show 4 = (2:ℕ)*2 by decide,fAtom_mul,h2,pow_two]
      rfl
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | exact fAtom_zero _ | exact fAtom_one _ | exact h2 | exact h4 |
        (unfold fLift; rw [fAtom_prime _ (by decide)]; rfl)
  · intro D v hv'
    have hr : ∀ v ∈ fChart8Data, v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4 := by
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
