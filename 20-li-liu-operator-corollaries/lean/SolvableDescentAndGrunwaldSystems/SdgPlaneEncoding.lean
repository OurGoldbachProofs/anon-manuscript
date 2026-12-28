import SolvableDescentAndGrunwaldSystems.SdgPlaneNormalization
import SolvableDescentAndGrunwaldSystems.SdgPlaneBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

attribute [local irreducible] excluded canonicalPlanes

def planeBits (p : Fin 7 → Fin 7 → ZMod 3) : planeSeven :=
  fun i => ⟨fun j => decide (normalizedPlane p i j = 2),fun h =>
    normalize_rows p i (fun j => of_decide_eq_true (congrFun h j))⟩

theorem planeBits_mem (p : Fin 7 → Fin 7 → ZMod 3) : planeBits p ∈ canonicalPlanes := by
  have h (j : Fin 7) : planeBits p ∉ excluded j := by
    intro e
    exact normalize_columns p j (fun i => of_decide_eq_true ((excluded_iff j _).mp e i))
  simp only [canonicalPlanes,Finset.mem_sdiff,Finset.mem_union, Finset.mem_univ, true_and, not_or]
  exact ⟨h 0,h 1⟩

def decodeBit (t : Bool) : ZMod 3 := if t then 2 else 1

theorem decode_plane (p : Fin 7 → Fin 7 → ZMod 3) (h : ∀ i j, p i j ≠ 0) (i j : Fin 7) :
    decodeBit ((planeBits p i).val j) = normalizedPlane p i j :=
  (show ∀ x : ZMod 3, x ≠ 0 → decodeBit (decide (x = 2)) = x by decide) _
    (normalize_nonzero p h i j)

end SolvableDescentAndGrunwaldSystems
