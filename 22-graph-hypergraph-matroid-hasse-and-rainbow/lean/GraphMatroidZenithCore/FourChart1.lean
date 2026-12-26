import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fChart1Data : List FRecord :=
  [(1,6,0),
   (1,6,4),
   (2,6,3),
   (2,6,6),
   (2,6,7),
   (2,6,18),
   (4,6,13),
   (4,6,8),
   (2,6,10),
   (4,6,14),
   (2,6,20),
   (2,6,16),
   (2,6,22),
   (1,6,9),
   (1,6,11),
   (4,6,15),
   (1,6,21),
   (1,7,0),
   (2,7,2),
   (2,7,4),
   (1,7,3),
   (1,7,6),
   (4,7,7),
   (4,7,18),
   (4,7,13),
   (2,7,8),
   (2,7,14),
   (1,7,20),
   (2,7,16),
   (1,12,0),
   (4,12,2),
   (2,12,4),
   (2,12,3),
   (4,12,5),
   (2,12,6),
   (2,12,7),
   (2,12,18),
   (4,12,13),
   (4,12,19),
   (2,12,10),
   (2,12,20),
   (2,12,16),
   (2,12,22),
   (1,12,9),
   (1,12,11),
   (2,12,21),
   (4,18,0),
   (2,18,1),
   (2,18,2),
   (4,18,4),
   (4,18,3),
   (2,18,5),
   (4,18,6),
   (4,18,18),
   (4,18,13),
   (4,13,0),
   (2,13,1),
   (4,13,4),
   (4,13,3),
   (2,13,18),
   (2,13,10),
   (1,19,0),
   (2,19,4),
   (2,19,3),
   (4,19,12),
   (4,19,8),
   (2,8,0),
   (1,8,1),
   (1,8,2),
   (2,8,4),
   (2,8,3),
   (1,8,5),
   (1,8,7),
   (1,8,12),
   (1,8,19),
   (4,10,0),
   (4,10,4),
   (4,10,3),
   (2,10,6),
   (2,10,18),
   (2,10,13),
   (5,6,0),
   (5,6,1),
   (5,6,2),
   (20,6,4),
   (20,6,5),
   (20,6,6),
   (10,6,7),
   (20,6,18),
   (5,6,13),
   (5,6,19),
   (20,6,8),
   (10,6,10),
   (10,6,14),
   (5,6,20),
   (10,6,16),
   (5,7,0),
   (5,7,1),
   (10,7,2),
   (20,7,4),
   (20,7,3),
   (10,7,6),
   (10,7,12),
   (5,7,18),
   (10,7,10),
   (5,7,14),
   (10,7,20),
   (10,7,16),
   (20,7,22),
   (5,12,0),
   (20,12,1),
   (20,12,4),
   (5,12,3),
   (10,12,5),
   (5,12,6),
   (5,12,7),
   (20,12,12),
   (10,12,18),
   (20,12,13),
   (20,12,19),
   (20,12,8),
   (10,12,10),
   (5,12,14),
   (5,12,20),
   (20,12,16),
   (20,12,22),
   (5,18,0),
   (10,18,2),
   (5,18,4),
   (5,18,3),
   (10,18,5),
   (10,18,18),
   (10,18,10),
   (10,13,0),
   (10,13,4),
   (10,13,3),
   (5,19,0),
   (5,19,4),
   (5,19,3),
   (10,8,0),
   (5,8,1),
   (5,8,2),
   (10,8,4),
   (10,8,3),
   (5,8,5),
   (5,8,7),
   (5,8,12),
   (5,8,19),
   (20,10,0),
   (20,10,4),
   (20,10,3),
   (10,10,6),
   (10,10,18),
   (10,10,13)]

theorem fChart1Check : fProve ![![1,0,0,0], ![1,1,1,1], ![5,1,2,4], ![7,1,4,2]] fChart1Data = true := by
  decide +kernel

variable {F : Type*} [Field F] [CharP F 2]

theorem fChart1 (t y z : F) (ht : t^2+t+1=0)
    (hv : fVol ![![1,0,0,0], ![1,1,1,1], ![y,1,t,t^2], ![z,1,t^2,t]] ≠ 0) : fSpan ![![1,0,0,0], ![1,1,1,1], ![y,1,t,t^2], ![z,1,t^2,t]] := by
  apply fProve_span _ _ fChart1Check t 0 y z ht _ _ _ hv
  · intro D
    have h2 := fAtom_prime (fValues t 0 y z D) Nat.prime_two
    have h4 : fAtom (fValues t 0 y z D) 4 = t^2 := by
      rw [show 4 = (2:ℕ)*2 by decide,fAtom_mul,h2,pow_two]
      rfl
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | exact fAtom_zero _ | exact fAtom_one _ | exact h2 | exact h4 |
        (unfold fLift; rw [fAtom_prime _ (by decide)]; rfl)
  · intro D v hv'
    have hr : ∀ v ∈ fChart1Data, v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4 ∨ v.1 = 5 ∨ v.1 = 10 ∨ v.1 = 20 := by
      decide +kernel
    rcases hr v hv' with h | h | h | h | h | h
    · rw [h,fAtom_one,fAtom_one]
    · rw [h]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,show 4 = (2:ℕ)*2 by decide, fAtom_mul]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,fAtom_prime _ (show Nat.Prime 5 by decide)]
      rfl
    · simp only [h,show 10 = (2:ℕ)*5 by decide, fAtom_mul,fAtom_prime _ (show Nat.Prime 5 by decide)]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,show 20 = (2:ℕ)*10 by decide,show 10 = (2:ℕ)*5 by decide, fAtom_mul,fAtom_prime _ (show Nat.Prime 5 by decide)]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl

end GraphMatroidZenith
