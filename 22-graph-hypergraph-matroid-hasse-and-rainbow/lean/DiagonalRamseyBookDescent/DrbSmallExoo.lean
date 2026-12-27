import Mathlib
import DiagonalRamseyBookDescent.DrbSmallSearch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

/-- Lower triangle of the modified 43-cycle, deleting 0 and subtracting 1 from each label.
Each successive block of 42 bits stores all lower red neighbours of one vertex. -/
def smallExooTable : ℕ :=
  134765800654916238421089883501072561001665693563506192488541317440382315481176918060644909883768993705025475465181962134552296669049224320909654172988764755039244502247108068274284210230677643891215928036973069592443332863747798208262199334366212733529102603255947888342324477383792717185023459590725191177731384236370483263874956257617266791885455575316282376995790958724703067811366874715839350032832557921724068709728046346152990437346950821850450716096561862336340033989169855451106337004501231033276296331593641781698198765568

def smallExoo (i : ℕ) : ℕ := smallExooTable >>> (i * 42)

set_option maxHeartbeats 2000000 in
theorem smallExooRed : smallSearch smallExoo true 42 4 (2^42 - 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem smallExooBlue : smallSearch smallExoo false 42 4 (2^42 - 1) = true := by
  decide +kernel

theorem smallExooNoClique : ¬smallGood (smallPaint smallExoo) (Finset.range 42) 5 5 := by
  exact not_or.mpr ⟨smallSearchNoClique _ smallExooRed, smallSearchNoClique _ smallExooBlue⟩

theorem smallRamsey55 : 43 ≤ smallRamsey 5 5 := by
  apply le_csInf (show {m | smallForces m 5 5}.Nonempty from ⟨_, smallClassical 4 4⟩)
  intro n hn
  by_contra! h
  change smallForces n 5 5 at hn
  exact smallExooNoClique (hn _ (smallPaintSym _) _ (by rw [Finset.card_range]; omega))


/-- Exoo's rule in labels 1 through 42. Arguments are distinct increasing labels. -/
def smallExooRule (a b : ℕ) : Bool :=
  let delta := b - a
  [1, 2, 7, 10, 12, 13, 14, 16, 18, 20, 21].contains (min delta (43 - delta)) &&
    !((delta == 1 && [4, 5, 6, 7, 13, 14, 15, 16, 23, 24, 30, 33, 39, 40, 41].contains a) ||
      (a == 11 && b == 32))

set_option maxHeartbeats 2000000 in
theorem smallExooEncoded {i j : ℕ} (hij : i < j) (hj : j < 42) :
    smallPaint smallExoo i j = smallExooRule (i+1) (j+1) := by
  have check : (List.range 42).all (fun y => (List.range y).all (fun x =>
      (smallExoo y).testBit x == smallExooRule (x+1) (y+1))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at check
  simpa only [smallPaint, max_eq_right hij.le, min_eq_left hij.le] using check j hj i hij

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.smallExooRed
#print axioms DiagonalRamseyBookDescent.smallExooBlue
#print axioms DiagonalRamseyBookDescent.smallExooNoClique
#print axioms DiagonalRamseyBookDescent.smallRamsey55
#print axioms DiagonalRamseyBookDescent.smallExooEncoded
