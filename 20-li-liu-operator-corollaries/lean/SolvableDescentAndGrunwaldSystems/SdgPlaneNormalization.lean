import SolvableDescentAndGrunwaldSystems.SdgRowNormalization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

def clearedRow (p : Fin 7 → Fin 7 → ZMod 3) (i j : Fin 7) :=
  p i j + clearLine (p i)

def normalizedPlane (p : Fin 7 → Fin 7 → ZMod 3) (i j : Fin 7) :=
  clearedRow p i j + clearLine (fun u => clearedRow p u j)

theorem normalize_nonzero (p : Fin 7 → Fin 7 → ZMod 3)
    (h : ∀ i j, p i j ≠ 0) (i j : Fin 7) : normalizedPlane p i j ≠ 0 :=
  clear_keeps_nonzero (fun u => clearedRow p u j)
    (fun u => clear_keeps_nonzero (p u) (h u) j) i

theorem normalize_rows (p : Fin 7 → Fin 7 → ZMod 3) (i : Fin 7) :
    ¬ ∀ j, normalizedPlane p i j = 2 :=
  fun h => clear_no_full (p i) (fun j =>
    clear_only_removes (fun u => clearedRow p u j) i (h j))

theorem normalize_columns (p : Fin 7 → Fin 7 → ZMod 3) (j : Fin 7) :
    ¬ ∀ i, normalizedPlane p i j = 2 :=
  clear_no_full (fun u => clearedRow p u j)

theorem normalized_difference (f : Fin 7 → Fin 7 → Fin 7 → ZMod 3) :
    adjacent (fun i => normalizedPlane (f i)) = adjacent f := by
  funext i j k
  let a := fun i j => clearLine (f i j)
  let b := fun i k => clearLine (fun j => clearedRow (f i) j k)
  unfold adjacent
  change delta (fun x y z => f x y z + a x y + b x z) _ _ _ _ _ _ = _
  rw [delta_add (fun x y z => f x y z + a x y) (fun x _ z => b x z),omit_middle,
    delta_add f (fun x y _ => a x y),omit_right,add_zero,add_zero]

end SolvableDescentAndGrunwaldSystems
