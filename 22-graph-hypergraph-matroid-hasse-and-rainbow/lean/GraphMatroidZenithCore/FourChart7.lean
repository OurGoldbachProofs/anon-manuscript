import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fChart7Data : List FRecord :=
  [(4,0,1),
   (4,0,2),
   (2,0,4),
   (4,0,6),
   (2,0,7),
   (4,0,12),
   (1,0,18),
   (1,0,19),
   (4,0,8),
   (4,0,20),
   (4,0,16),
   (2,0,22),
   (1,0,11),
   (2,0,15),
   (2,0,21),
   (4,1,0),
   (2,1,1),
   (2,1,4),
   (1,1,3),
   (4,1,6),
   (1,1,7),
   (2,1,12),
   (2,1,18),
   (4,1,13),
   (2,1,19),
   (4,1,8),
   (1,1,10),
   (4,1,14),
   (4,1,20),
   (2,1,16),
   (1,1,22),
   (1,1,11),
   (2,1,15),
   (2,1,21),
   (1,2,0),
   (1,2,1),
   (4,2,2),
   (1,2,4),
   (4,2,3),
   (4,2,5),
   (4,2,6),
   (4,2,7),
   (4,2,12),
   (4,2,18),
   (1,2,13),
   (1,2,19),
   (4,2,8),
   (2,2,10),
   (2,2,14),
   (2,2,20),
   (4,2,22),
   (2,2,9),
   (4,4,2),
   (4,4,4),
   (1,4,3),
   (1,4,6),
   (4,4,12),
   (2,4,18),
   (2,4,13),
   (2,4,19),
   (1,4,10),
   (2,4,14),
   (4,4,20),
   (1,4,16),
   (1,4,22),
   (2,3,0),
   (2,3,1),
   (1,3,4),
   (2,3,6),
   (2,3,7),
   (2,3,12),
   (4,3,18),
   (2,3,13),
   (4,3,8),
   (2,3,10),
   (1,3,16),
   (4,5,0),
   (1,5,2),
   (2,5,4),
   (1,5,6),
   (2,5,7),
   (4,5,12),
   (4,5,8),
   (1,5,14),
   (2,5,20),
   (1,6,2),
   (2,6,4),
   (2,6,7),
   (1,6,18),
   (1,6,13),
   (4,6,8),
   (2,6,14),
   (1,6,20),
   (2,7,0),
   (1,7,1),
   (4,7,4),
   (2,7,3),
   (4,7,6),
   (4,7,18),
   (4,7,13),
   (2,12,0),
   (1,12,2),
   (2,12,4),
   (4,12,3),
   (1,12,7),
   (1,12,12),
   (1,12,18),
   (1,12,13),
   (4,13,0),
   (4,13,1),
   (4,13,3)]

theorem fChart7Check : fProve ![![1,1,1,1], ![1,1,2,4], ![1,1,4,2], ![1,3,0,0]] fChart7Data = true := by
  decide +kernel

variable {F : Type*} [Field F] [CharP F 2]

theorem fChart7 (t x : F) (ht : t^2+t+1=0)
    (hv : fVol ![![1,1,1,1], ![1,1,t,t^2], ![1,1,t^2,t], ![1,x,0,0]] ≠ 0) : fSpan ![![1,1,1,1], ![1,1,t,t^2], ![1,1,t^2,t], ![1,x,0,0]] := by
  apply fProve_span _ _ fChart7Check t x 0 0 ht _ _ _ hv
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
    have hr : ∀ v ∈ fChart7Data, v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4 := by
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
