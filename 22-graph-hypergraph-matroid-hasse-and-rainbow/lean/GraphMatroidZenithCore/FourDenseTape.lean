import GraphMatroidZenithCore.FourTape

namespace GraphMatroidZenith
open GraphMatroidApex Equiv

def fWCode (B : FBlock ℕ) : List ℕ :=
  [B 0 1*B 1 2*B 2 3*B 3 0,
   B 0 1*B 1 3*B 2 0*B 3 2,
   B 0 2*B 1 0*B 2 3*B 3 1,
   B 0 2*B 1 3*B 2 1*B 3 0,
   B 0 3*B 1 0*B 2 1*B 3 2,
   B 0 3*B 1 2*B 2 0*B 3 1]

def fWList (l : List (ℕ × Fin 24)) : List ℕ :=
  l.flatMap fun (c,s) => fTimes c (fWCode (fDCode ∘ fRow s))

def fConsequence (l : List (ℕ × Fin 24)) (y : List ℕ) :=
  fPairs (fStack 16 ((y ++ fWList l).map fun i => [i]))

def fRectangle (B : FBlock ℕ) := B 0 2*B 0 3*B 1 2*B 1 3*B 2 0*B 2 1*B 3 0*B 3 1

def fYCode (B : FBlock ℕ) : List ℕ :=
  [B 0 2*B 0 3*B 1 0*B 1 3*B 2 1*B 2 2*B 3 0*B 3 1,
   B 0 0*B 0 3*B 1 2*B 1 3*B 2 1*B 2 2*B 3 0*B 3 1,
   B 0 2*B 0 3*B 1 0*B 1 2*B 2 1*B 2 3*B 3 0*B 3 1,
   B 0 0*B 0 2*B 1 2*B 1 3*B 2 1*B 2 3*B 3 0*B 3 1,
   B 0 3*B 0 3*B 1 0*B 1 2*B 2 0*B 2 2*B 3 1*B 3 1,
   B 0 0*B 0 2*B 1 3*B 1 3*B 2 0*B 2 2*B 3 1*B 3 1,
   B 0 3*B 0 3*B 1 0*B 1 0*B 2 2*B 2 2*B 3 1*B 3 1,
   B 0 0*B 0 0*B 1 3*B 1 3*B 2 2*B 2 2*B 3 1*B 3 1,
   B 0 0*B 0 3*B 1 2*B 1 2*B 2 0*B 2 3*B 3 1*B 3 1,
   B 0 2*B 0 2*B 1 0*B 1 3*B 2 0*B 2 3*B 3 1*B 3 1,
   B 0 2*B 0 2*B 1 0*B 1 0*B 2 3*B 2 3*B 3 1*B 3 1,
   B 0 0*B 0 0*B 1 2*B 1 2*B 2 3*B 2 3*B 3 1*B 3 1,
   B 0 2*B 0 3*B 1 1*B 1 3*B 2 0*B 2 1*B 3 0*B 3 2,
   B 0 1*B 0 3*B 1 2*B 1 3*B 2 0*B 2 1*B 3 0*B 3 2,
   B 0 3*B 0 3*B 1 1*B 1 2*B 2 0*B 2 0*B 3 1*B 3 2,
   B 0 1*B 0 2*B 1 3*B 1 3*B 2 0*B 2 0*B 3 1*B 3 2,
   B 0 3*B 0 3*B 1 1*B 1 1*B 2 0*B 2 0*B 3 2*B 3 2,
   B 0 1*B 0 1*B 1 3*B 1 3*B 2 0*B 2 0*B 3 2*B 3 2,
   B 0 2*B 0 3*B 1 1*B 1 2*B 2 0*B 2 1*B 3 0*B 3 3,
   B 0 1*B 0 2*B 1 2*B 1 3*B 2 0*B 2 1*B 3 0*B 3 3,
   B 0 1*B 0 3*B 1 2*B 1 2*B 2 0*B 2 0*B 3 1*B 3 3,
   B 0 2*B 0 2*B 1 1*B 1 3*B 2 0*B 2 0*B 3 1*B 3 3,
   B 0 2*B 0 2*B 1 1*B 1 1*B 2 0*B 2 0*B 3 3*B 3 3,
   B 0 1*B 0 1*B 1 2*B 1 2*B 2 0*B 2 0*B 3 3*B 3 3]

variable {F : Type*} [Field F] [CharP F 2]

def fYValue (B : FBlock F) : F :=
  B 0 2*B 0 3*B 1 0*B 1 3*B 2 1*B 2 2*B 3 0*B 3 1 +
  B 0 0*B 0 3*B 1 2*B 1 3*B 2 1*B 2 2*B 3 0*B 3 1 +
  B 0 2*B 0 3*B 1 0*B 1 2*B 2 1*B 2 3*B 3 0*B 3 1 +
  B 0 0*B 0 2*B 1 2*B 1 3*B 2 1*B 2 3*B 3 0*B 3 1 +
  B 0 3*B 0 3*B 1 0*B 1 2*B 2 0*B 2 2*B 3 1*B 3 1 +
  B 0 0*B 0 2*B 1 3*B 1 3*B 2 0*B 2 2*B 3 1*B 3 1 +
  B 0 3*B 0 3*B 1 0*B 1 0*B 2 2*B 2 2*B 3 1*B 3 1 +
  B 0 0*B 0 0*B 1 3*B 1 3*B 2 2*B 2 2*B 3 1*B 3 1 +
  B 0 0*B 0 3*B 1 2*B 1 2*B 2 0*B 2 3*B 3 1*B 3 1 +
  B 0 2*B 0 2*B 1 0*B 1 3*B 2 0*B 2 3*B 3 1*B 3 1 +
  B 0 2*B 0 2*B 1 0*B 1 0*B 2 3*B 2 3*B 3 1*B 3 1 +
  B 0 0*B 0 0*B 1 2*B 1 2*B 2 3*B 2 3*B 3 1*B 3 1 +
  B 0 2*B 0 3*B 1 1*B 1 3*B 2 0*B 2 1*B 3 0*B 3 2 +
  B 0 1*B 0 3*B 1 2*B 1 3*B 2 0*B 2 1*B 3 0*B 3 2 +
  B 0 3*B 0 3*B 1 1*B 1 2*B 2 0*B 2 0*B 3 1*B 3 2 +
  B 0 1*B 0 2*B 1 3*B 1 3*B 2 0*B 2 0*B 3 1*B 3 2 +
  B 0 3*B 0 3*B 1 1*B 1 1*B 2 0*B 2 0*B 3 2*B 3 2 +
  B 0 1*B 0 1*B 1 3*B 1 3*B 2 0*B 2 0*B 3 2*B 3 2 +
  B 0 2*B 0 3*B 1 1*B 1 2*B 2 0*B 2 1*B 3 0*B 3 3 +
  B 0 1*B 0 2*B 1 2*B 1 3*B 2 0*B 2 1*B 3 0*B 3 3 +
  B 0 1*B 0 3*B 1 2*B 1 2*B 2 0*B 2 0*B 3 1*B 3 3 +
  B 0 2*B 0 2*B 1 1*B 1 3*B 2 0*B 2 0*B 3 1*B 3 3 +
  B 0 2*B 0 2*B 1 1*B 1 1*B 2 0*B 2 0*B 3 3*B 3 3 +
  B 0 1*B 0 1*B 1 2*B 1 2*B 2 0*B 2 0*B 3 3*B 3 3

theorem fWCode_eval (V : ℕ → F) (B : FBlock ℕ) :
    fEval V (fWCode B) = fWt (fLift V B) := by
  simp only [fWCode,fEval_cons,fEval_nil,fWt,weight,fLift,fAtom_mul]
  grind

omit [CharP F 2] in
theorem fYCode_eval (V : ℕ → F) (B : FBlock ℕ) :
    fEval V (fYCode B) = fYValue (fLift V B) := by
  simp only [fYCode,fEval_cons,fEval_nil,fYValue,fLift,fAtom_mul,add_zero,add_assoc]

theorem fWList_zero (V : ℕ → F) (hz : fZeros (fLift V fDCode)) (l : List (ℕ × Fin 24)) :
    fEval V (fWList l) = 0 := by
  induction l with
  | nil => exact fEval_nil _
  | cons v l ih =>
    obtain ⟨c,s⟩ := v
    have he : fEval V (fWCode (fDCode ∘ fRow s)) = 0 := by
      rw [fWCode_eval]
      exact hz (fPerm s)
    change fEval V (fTimes c (fWCode (fDCode ∘ fRow s)) ++ fWList l) = 0
    rw [fEval_append,fEval_times,he,mul_zero,ih,add_zero]

theorem fConsequence_zero (V : ℕ → F) (hz : fZeros (fLift V fDCode))
    (l : List (ℕ × Fin 24)) (y : List ℕ) (h : fConsequence l y = true) :
    fEval V y = 0 := by
  have hx := fPairs_eval V (fStack 16 ((y ++ fWList l).map fun i => [i])) h
  have he (a : List ℕ) : (a.map fun i => [i]).flatten = a := by
    induction a with
    | nil => rfl
    | cons x a ih => simp [ih]
  rw [fStack_eval,he,fEval_append,fWList_zero V hz,add_zero] at hx
  exact hx

end GraphMatroidZenith
