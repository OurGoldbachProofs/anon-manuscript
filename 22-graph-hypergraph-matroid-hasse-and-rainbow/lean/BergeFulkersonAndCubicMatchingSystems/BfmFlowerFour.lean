import BergeFulkersonAndCubicMatchingSystems.BfmFlowerSeparation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! A separate four-row table covers every flower without repetitions
of columns outside the same X,Y,Z,(X,W)* pattern. Bits 0–3 denote the
four matching labels. Triangle expansion preserves the cover. -/

def mask : Phase → Bar → Nat
  | .x, .ab => 3
  | .x, .bc => 4
  | .x, .bd => 8
  | .x, .aa => 8
  | .x, .cd => 1
  | .x, .dc => 6
  | .y, .ab => 5
  | .y, .bc => 8
  | .y, .bd => 2
  | .y, .aa => 2
  | .y, .cd => 1
  | .y, .dc => 12
  | .z, .ab => 9
  | .z, .bc => 2
  | .z, .bd => 4
  | .z, .aa => 4
  | .z, .cd => 1
  | .z, .dc => 10
  | .w, .ab => 3
  | .w, .bc => 8
  | .w, .bd => 4
  | .w, .aa => 4
  | .w, .cd => 1
  | .w, .dc => 10

def tripleMask (p q : Phase) : Node → Star Nat
  | .a => (mask q .ab, mask q .aa, mask p .aa)
  | .b => (mask q .ab, mask q .bc, mask q .bd)
  | .c => (mask q .bc, mask q .cd, mask p .dc)
  | .d => (mask q .bd, mask q .dc, mask p .cd)

theorem maskLaw (p q : Phase) (h : Link p q) (u : Node) :
    ∀ i : Fin 4, One (fun m => Nat.testBit m i.val) (tripleMask p q u) := by
  unfold One
  cases h <;> cases u <;> decide +kernel

theorem maskCover (q : Phase) (t : Bar) :
    ∃ i : Fin 4, Nat.testBit (mask q t) i.val = true := by
  cases q <;> cases t <;> decide +kernel

theorem flowerFour (k : Nat) : Cover 4 (graph k) := by
  refine ⟨fun j e => Nat.testBit (mask (phase e.1) e.2) j.val, ?_, fun e => maskCover _ _⟩
  rintro j ⟨i,u⟩
  cases u
  · exact maskLaw _ _ (linked i) .a j
  · exact maskLaw _ _ (linked i) .b j
  · exact maskLaw _ _ (linked i) .c j
  · exact maskLaw _ _ (linked i) .d j

theorem expandedFour (k : Nat) : Cover 4 (expanded k).star :=
  Tri.liftCover (flower k) (flowerFour k)

/-- A four-cover for all thirty vertices of the triangle expansion of
Petersen. Base edges and opposite triangle edges have separate labels. -/
def p30mask : Tri.Line (Fin 10) (Fin 15) → Nat
  | .inl e => ![9,10,1,6,5,9,2,2,5,1,3,12,4,8,12] e
  | .inr (v,i) => (![![8,4,2], ![1,2,4], ![10,1,4], ![1,6,8], ![2,1,8],
    ![8,4,2], ![2,1,12], ![9,2,4], ![2,5,8], ![2,1,12]] v) i

def p30rows (i : Fin 4) (e : Tri.Line (Fin 10) (Fin 15)) : Bool :=
  Nat.testBit (p30mask e) i.val

theorem p30Four : Cover 4 p30.star := by
  refine ⟨p30rows, ?_, ?_⟩
  · have h : ∀ i a b, One (p30rows i) (p30.star (a,b)) := by
      unfold One
      decide +kernel
    exact fun i v => h i v.1 v.2
  · rintro (e | ⟨v,j⟩)
    · exact (by decide +kernel : ∀ e, ∃ i, p30rows i (.inl e) = true) e
    · exact (by decide +kernel : ∀ v j, ∃ i, p30rows i (.inr (v,j)) = true) v j

end Bfm.Flower
