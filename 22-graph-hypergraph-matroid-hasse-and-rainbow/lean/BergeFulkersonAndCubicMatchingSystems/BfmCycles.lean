import BergeFulkersonAndCubicMatchingSystems.BfmPetersenMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

variable {E V : Type}

def weight (f : E → Bool) (e : E) := (f e).toNat

def EvenRow (g : V → Star E) (f : E → Bool) :=
  ∀ v, Maz.degree (weight f) (g v) % 2 = 0

def FiveCDC (g : V → Star E) : Prop :=
  ∃ c : Fin 5 → E → Bool, (∀ i, EvenRow g (c i)) ∧ ∀ e, Maz.five (fun i => weight (c i)) e = 2

def SixCDC (g : V → Star E) : Prop :=
  ∃ c : Fin 6 → E → Bool, (∀ i, EvenRow g (c i)) ∧ ∀ e, Twice c e

def Factor (g : V → Star E) (f : E → Bool) :=
  ∀ v, Maz.degree (weight f) (g v) = 2

def SixFour (g : V → Star E) : Prop :=
  ∃ c : Fin 6 → E → Bool, (∀ i, Factor g (c i)) ∧ ∀ e, Maz.six (fun i => weight (c i)) e = 4

theorem negCount (a : Bool) : (!a).toNat + a.toNat = 1 := by cases a <;> rfl

theorem complementFactor {g : V → Star E} {m : E → Bool} :
    Perfect g m ↔ Factor g (fun e => !(m e)) := by
  unfold Perfect One Factor
  apply forall_congr'
  intro v
  simp only [Maz.degree, weight]
  have a := negCount (m (g v).1)
  have b := negCount (m (g v).2.1)
  have c := negCount (m (g v).2.2)
  omega

theorem negSix (m : Fin 6 → E → Bool) (e : E) :
    Maz.six (fun i => weight (fun j => !(m i j))) e + Maz.six (fun i => weight (m i)) e = 6 := by
  simp only [Maz.six, weight]
  have a := negCount (m 0 e)
  have b := negCount (m 1 e)
  have c := negCount (m 2 e)
  have d := negCount (m 3 e)
  have g := negCount (m 4 e)
  have h := negCount (m 5 e)
  omega

theorem sixFourIff {g : V → Star E} : BF g ↔ SixFour g := by
  constructor
  · rintro ⟨m,h,t⟩
    refine ⟨fun i e => !(m i e), fun i => complementFactor.mp (h i), fun e => ?_⟩
    change Maz.six (fun i => weight (fun j => !(m i j))) e = 4
    have a : Maz.six (fun i => weight (m i)) e = 2 := t e
    have b := negSix m e
    omega
  · rintro ⟨m,h,t⟩
    refine ⟨fun i e => !(m i e), fun i => complementFactor.mpr ?_, fun e => ?_⟩
    · simpa only [Bool.not_not] using h i
    · change Maz.six (fun i => weight (fun j => !(m i j))) e = 2
      have a := t e
      have b := negSix m e
      omega

theorem fiveToSixCDC {g : V → Star E} (h : FiveCDC g) : SixCDC g := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨![c 0,c 1,c 2,c 3,c 4,fun _ => false], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
    · exact hc 4
    · exact fun _ => rfl
  · exact fun e => he e

def pCycles (i : Fin 5) (e : Fin 15) : Bool :=
  ((![31,3393,6786,25000,30324] : Fin 5 → Nat) i >>> e.val) % 2 == 1

theorem petersenCDC {g : V → Star E} : Petersen g → FiveCDC g := by
  rintro ⟨p,h⟩
  have hc : ∀ i, EvenRow Maz.ps (pCycles i) := by unfold EvenRow; decide +kernel
  have he : ∀ e, Maz.five (fun i => weight (pCycles i)) e = 2 := by decide +kernel
  refine ⟨fun i e => pCycles i (p e), fun i v => ?_, fun e => he (p e)⟩
  obtain ⟨w,hv⟩ := h v
  exact (congrArg (· % 2) (hv.weight (weight (pCycles i)))).trans (hc i w)

end Bfm
