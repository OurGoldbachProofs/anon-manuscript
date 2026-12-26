import NonSplitAllGenusTwist.RootFamily
import NonSplitAllGenusTwist.Greedy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Nested triples, the two-adic seed, and separated auxiliary primes. -/
namespace NonSplitAllGenusTwist.Family
open Finset
abbrev F := ZMod 2

def depth (g p : ℕ) := if p = 2 then 8*g + 8 else 2*g + 2

def template (g l i p : ℕ) : ℕ :=
  if p = l then if i = 1 then l else i
  else if i = 0 then 0
  else if p = 2 then (if Odd i then 1 else 4) * 2 ^ (8*(g - ((i+1)/2)))
  else (if Odd i then 1 else 2) * p ^ (2*(g - ((i+1)/2)))
/-- Seed coordinates are the first two signs, the first two 5-bits, then
the two valuations. The real plane is the line with first sign zero. -/
abbrev Six := Fin 6 → F

def seed (v : Six) : Prop :=
  ∃ a b c : F, v = ![a,0,c,b,0,0]

theorem transverse (v : Six) (h : seed v)
    (hr : v 0 = 0) (hu : v 2 = 0) (hv : v 3 = 0) : v = 0 := by
  obtain ⟨a,b,c,rfl⟩ := h
  simp at hr hu hv
  ext i
  fin_cases i <;> simp [hr,hu,hv]

theorem all_blocks {g : ℕ} (v : Fin g → Six) (h : ∀ i, seed (v i))
    (hr : ∀ i, v i 0 = 0) (hu : ∀ i, v i 2 = 0) (hv : ∀ i, v i 3 = 0) :
    v = 0 := funext fun i => transverse (v i) (h i) (hr i) (hu i) (hv i)

end NonSplitAllGenusTwist.Family
