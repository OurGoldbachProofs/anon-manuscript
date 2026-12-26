import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fChart4Data : List FRecord :=
  [(4,0,0),
   (2,0,2),
   (4,0,4),
   (4,0,7),
   (2,0,12),
   (4,0,18),
   (2,0,19),
   (1,0,8),
   (1,0,14),
   (2,0,20),
   (2,0,22),
   (4,1,0),
   (1,1,1),
   (2,1,2),
   (4,1,4),
   (2,1,7),
   (4,1,12),
   (2,1,18),
   (1,1,13),
   (2,1,19),
   (1,1,8),
   (1,1,14),
   (4,1,20),
   (1,1,16),
   (2,1,22),
   (4,2,0),
   (2,2,4),
   (2,2,6),
   (1,2,7),
   (2,2,12),
   (4,2,13),
   (2,2,19),
   (1,2,8),
   (4,2,10),
   (4,2,20),
   (4,2,16),
   (2,2,22),
   (1,4,0),
   (4,4,1),
   (4,4,2),
   (4,4,6),
   (1,4,7),
   (4,4,12),
   (1,4,13),
   (1,4,8),
   (2,4,10),
   (2,4,20),
   (1,4,16),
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
   (4,19,8),
   (5,0,0),
   (10,0,1),
   (10,0,2),
   (10,0,4),
   (20,0,7),
   (20,0,12),
   (20,0,18),
   (5,0,13),
   (5,0,19),
   (5,0,16),
   (5,0,22),
   (20,1,0),
   (5,1,1),
   (5,1,2),
   (5,1,4),
   (10,1,7),
   (10,1,12),
   (10,1,18),
   (20,1,13),
   (20,1,19),
   (20,1,16),
   (20,1,22),
   (5,2,0),
   (20,2,2),
   (20,2,6),
   (10,2,7),
   (10,2,12),
   (10,2,18),
   (5,2,13),
   (5,2,19),
   (20,2,8),
   (5,2,16),
   (5,2,22),
   (5,4,1),
   (20,4,2),
   (5,4,4),
   (10,4,6),
   (20,4,7),
   (20,4,12),
   (20,4,18),
   (10,4,8),
   (28,0,1),
   (28,0,4),
   (28,0,6),
   (28,0,8),
   (14,1,1),
   (14,1,4),
   (14,1,6),
   (14,1,8),
   (7,2,1),
   (7,2,4),
   (7,2,6),
   (7,2,8),
   (7,4,1),
   (7,4,4),
   (7,4,6),
   (7,4,8)]

theorem fChart4Check : fProve ![![1,1,5,7], ![0,1,1,1], ![0,1,2,4], ![0,1,4,2]] fChart4Data = true := by
  decide +kernel

variable {F : Type*} [Field F] [CharP F 2]

theorem fChart4 (t y z : F) (ht : t^2+t+1=0)
    (hv : fVol ![![1,1,y,z], ![0,1,1,1], ![0,1,t,t^2], ![0,1,t^2,t]] ≠ 0) : fSpan ![![1,1,y,z], ![0,1,1,1], ![0,1,t,t^2], ![0,1,t^2,t]] := by
  apply fProve_span _ _ fChart4Check t 0 y z ht _ _ _ hv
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
    have hr : ∀ v ∈ fChart4Data, v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 4 ∨ v.1 = 5 ∨ v.1 = 7 ∨ v.1 = 10 ∨ v.1 = 14 ∨ v.1 = 20 ∨ v.1 = 28 := by
      decide +kernel
    rcases hr v hv' with h | h | h | h | h | h | h | h | h
    · rw [h,fAtom_one,fAtom_one]
    · rw [h]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,show 4 = (2:ℕ)*2 by decide, fAtom_mul]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,fAtom_prime _ (show Nat.Prime 5 by decide)]
      rfl
    · simp only [h,fAtom_prime _ (show Nat.Prime 7 by decide)]
      rfl
    · simp only [h,show 10 = (2:ℕ)*5 by decide, fAtom_mul,fAtom_prime _ (show Nat.Prime 5 by decide)]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,show 14 = (2:ℕ)*7 by decide, fAtom_mul,fAtom_prime _ (show Nat.Prime 7 by decide)]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,show 20 = (2:ℕ)*10 by decide,show 10 = (2:ℕ)*5 by decide, fAtom_mul,fAtom_prime _ (show Nat.Prime 5 by decide)]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl
    · simp only [h,show 28 = (2:ℕ)*14 by decide,show 14 = (2:ℕ)*7 by decide, fAtom_mul,fAtom_prime _ (show Nat.Prime 7 by decide)]
      simp only [fAtom_prime _ Nat.prime_two]
      rfl

end GraphMatroidZenith
