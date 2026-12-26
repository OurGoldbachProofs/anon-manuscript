import GraphMatroidZenithCore.FourBits

namespace GraphMatroidZenith
open GraphMatroidApex Equiv

def fRow : Fin 24 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],
    ![0,1,3,2],
    ![0,2,1,3],
    ![0,2,3,1],
    ![0,3,1,2],
    ![0,3,2,1],
    ![1,0,2,3],
    ![1,0,3,2],
    ![1,2,0,3],
    ![1,2,3,0],
    ![1,3,0,2],
    ![1,3,2,0],
    ![2,0,1,3],
    ![2,0,3,1],
    ![2,1,0,3],
    ![2,1,3,0],
    ![2,3,0,1],
    ![2,3,1,0],
    ![3,0,1,2],
    ![3,0,2,1],
    ![3,1,0,2],
    ![3,1,2,0],
    ![3,2,0,1],
    ![3,2,1,0]]

theorem fRow_inj : ∀ i : Fin 24, ∀ j k, fRow i j = fRow i k → j = k := by
  decide +kernel

noncomputable def fPerm (i : Fin 24) : FPerm :=
  Equiv.ofBijective (fRow i) (Finite.injective_iff_bijective.mp fun _ _ => fRow_inj _ _ _)

abbrev FRecord := ℕ × Fin 24 × Fin 24

def fDCode : FBlock ℕ :=
  ![![11,13,17,19], ![23,29,31,37], ![41,43,47,53], ![59,61,67,71]]

def fVCode (B : FBlock ℕ) : List ℕ :=
  [B 0 0*B 1 1*B 2 2*B 3 3,
   B 0 0*B 1 1*B 2 3*B 3 2,
   B 0 0*B 1 2*B 2 1*B 3 3,
   B 0 0*B 1 2*B 2 3*B 3 1,
   B 0 0*B 1 3*B 2 1*B 3 2,
   B 0 0*B 1 3*B 2 2*B 3 1,
   B 0 1*B 1 0*B 2 2*B 3 3,
   B 0 1*B 1 0*B 2 3*B 3 2,
   B 0 1*B 1 2*B 2 0*B 3 3,
   B 0 1*B 1 2*B 2 3*B 3 0,
   B 0 1*B 1 3*B 2 0*B 3 2,
   B 0 1*B 1 3*B 2 2*B 3 0,
   B 0 2*B 1 0*B 2 1*B 3 3,
   B 0 2*B 1 0*B 2 3*B 3 1,
   B 0 2*B 1 1*B 2 0*B 3 3,
   B 0 2*B 1 1*B 2 3*B 3 0,
   B 0 2*B 1 3*B 2 0*B 3 1,
   B 0 2*B 1 3*B 2 1*B 3 0,
   B 0 3*B 1 0*B 2 1*B 3 2,
   B 0 3*B 1 0*B 2 2*B 3 1,
   B 0 3*B 1 1*B 2 0*B 3 2,
   B 0 3*B 1 1*B 2 2*B 3 0,
   B 0 3*B 1 2*B 2 0*B 3 1,
   B 0 3*B 1 2*B 2 1*B 3 0]

def fBox (b d : Quad ℕ) (i j : Fin 4) : List ℕ := [b i*d j,b j*d i]

def fECode (B D : FBlock ℕ) : List ℕ :=
  fCross (fCross (fBox (B 0) (D 0) 2 3) (fBox (B 1) (D 1) 3 2))
    (fCross (fBox (B 2) (D 2) 0 1) (fBox (B 3) (D 3) 1 0)) ++
  fCross (fCross (fBox (B 0) (D 0) 2 3) (fBox (B 1) (D 1) 0 3))
    (fCross (fBox (B 2) (D 2) 0 1) (fBox (B 3) (D 3) 2 1)) ++
  fCross (fCross (fBox (B 0) (D 0) 2 3) (fBox (B 1) (D 1) 2 0))
    (fCross (fBox (B 2) (D 2) 1 3) (fBox (B 3) (D 3) 1 0)) ++
  fCross (fCross (fBox (B 0) (D 0) 3 1) (fBox (B 1) (D 1) 3 2))
    (fCross (fBox (B 2) (D 2) 0 1) (fBox (B 3) (D 3) 0 2)) ++
  fCross (fCross (fBox (B 0) (D 0) 3 1) (fBox (B 1) (D 1) 2 0))
    (fCross (fBox (B 2) (D 2) 1 3) (fBox (B 3) (D 3) 0 2)) ++
  fCross (fCross (fBox (B 0) (D 0) 3 1) (fBox (B 1) (D 1) 2 0))
    (fCross (fBox (B 2) (D 2) 3 0) (fBox (B 3) (D 3) 2 1)) ++
  fCross (fCross (fBox (B 0) (D 0) 1 2) (fBox (B 1) (D 1) 3 2))
    (fCross (fBox (B 2) (D 2) 3 0) (fBox (B 3) (D 3) 1 0)) ++
  fCross (fCross (fBox (B 0) (D 0) 1 2) (fBox (B 1) (D 1) 0 3))
    (fCross (fBox (B 2) (D 2) 1 3) (fBox (B 3) (D 3) 0 2)) ++
  fCross (fCross (fBox (B 0) (D 0) 1 2) (fBox (B 1) (D 1) 0 3))
    (fCross (fBox (B 2) (D 2) 3 0) (fBox (B 3) (D 3) 2 1))

def fTape (B : FBlock ℕ) (l : List FRecord) : List ℕ :=
  l.flatMap fun (c,s,u) => fTimes c (fECode (B ∘ fRow s) (fDCode ∘ fRow u))

def fProve (B : FBlock ℕ) (l : List FRecord) : Bool :=
  fCheck (fTape B l ++ fCross (fVCode B) (fVCode fDCode))

variable {F : Type*} [Field F]
noncomputable def fLift (V : ℕ → F) (B : FBlock ℕ) : FBlock F :=
  fun i j => fAtom V (B i j)

def fValues (t x y z : F) (D : FBlock F) : ℕ → F
  | 2 => t
  | 3 => x
  | 5 => y
  | 7 => z
  | 11 => D 0 0
  | 13 => D 0 1
  | 17 => D 0 2
  | 19 => D 0 3
  | 23 => D 1 0
  | 29 => D 1 1
  | 31 => D 1 2
  | 37 => D 1 3
  | 41 => D 2 0
  | 43 => D 2 1
  | 47 => D 2 2
  | 53 => D 2 3
  | 59 => D 3 0
  | 61 => D 3 1
  | 67 => D 3 2
  | 71 => D 3 3
  | _ => 0

theorem fValues_D (t x y z : F) (D : FBlock F) : fLift (fValues t x y z D) fDCode = D := by
  funext i j
  unfold fLift
  fin_cases i <;> fin_cases j <;> rw [fAtom_prime _ (by decide)] <;> rfl

variable [CharP F 2]

theorem fVCode_eval (V : ℕ → F) (B : FBlock ℕ) :
    fEval V (fVCode B) = fVol (fLift V B) := by
  simp only [fVCode, fEval_cons, fEval_nil, fVol, volume, fLift, fAtom_mul]
  grind

theorem fECode_eval (V : ℕ → F) (B D : FBlock ℕ) :
    fEval V (fECode B D) = fEnd (fLift V B) (fLift V D) := by
  simp only [fECode, fEval_append, fEval_cross, fBox, fEval_cons, fEval_nil, fEnd, endDet,
    fLift, fAtom_mul, add_zero]
  grind

noncomputable def fLinear (V : ℕ → F) (B : FBlock F) (l : List FRecord) :
    FBlock F → F :=
  (l.map fun (c,s,u) => fAtom V c • fGenerator B (fPerm s) (fPerm u)).sum

theorem fLinear_eval (V W : ℕ → F) (B : FBlock ℕ) (l : List FRecord)
    (h : ∀ v ∈ l, fAtom V v.1 = fAtom W v.1) :
    fEval V (fTape B l) = fLinear W (fLift V B) l (fLift V fDCode) := by
  induction l with
  | nil => simp [fTape, fLinear, fEval_nil]
  | cons v l ih =>
    obtain ⟨c,s,u⟩ := v
    have hc : fAtom V c = fAtom W c := h _ List.mem_cons_self
    have hi := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [fTape, List.flatMap_cons, fEval_append, fEval_times, fECode_eval, hc]
    unfold fTape fLinear at *
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ← hi]
    rfl

omit [CharP F 2] in
theorem fLinear_mem (B : FBlock F) (S : Submodule F (FBlock F → F))
    (hS : ∀ p q, fGenerator B p q ∈ S) (V : ℕ → F) (l : List FRecord) :
    fLinear V B l ∈ S := by
  apply S.list_sum_mem
  intro v hv
  obtain ⟨⟨c,s,u⟩,_,rfl⟩ := List.mem_map.mp hv
  exact S.smul_mem _ (hS _ _)

theorem fProve_span (B : FBlock ℕ) (l : List FRecord) (h : fProve B l = true)
    (t x y z : F) (ht : t^2 + t + 1 = 0) (M : FBlock F)
    (hm : ∀ D, fLift (fValues t x y z D) B = M)
    (hc : ∀ D, ∀ v ∈ l, fAtom (fValues t x y z D) v.1 = fAtom (fValues t x y z 0) v.1)
    (hv : fVol M ≠ 0) : fSpan M := by
  intro S hS
  apply fSpan_scale S hv
  have e : (fun D => fVol M * fVol D) = fLinear (fValues t x y z 0) M l := by
    funext D
    have H := fCheck_eval (fValues t x y z D) ht _ h
    rw [fEval_append, fEval_cross, fVCode_eval, fVCode_eval, fLinear_eval _ _ B l (hc D),
      fValues_D, hm] at H
    grind
  rw [e]
  exact fLinear_mem M S hS _ _

end GraphMatroidZenith
