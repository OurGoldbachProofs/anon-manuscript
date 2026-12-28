import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

def twistEdges (flip : Bool) : List (Fin 14 × Fin 14) :=
  [(0,3),(1,4),(0,5),(3,5),(1,6),(2,6),(0,7),(1,7),(4,7)] ++
  if flip then [(1,9),(0,10),(1,11),(9,11),(0,12),(8,12),(1,13),(0,13),(10,13)]
  else [(0,9),(1,10),(0,11),(9,11),(1,12),(8,12),(0,13),(1,13),(10,13)]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

-- The distinguished value 14 leaves every edge present.
def twistEnds (b : Bool) (i : Fin 18) : Fin 14 × Fin 14 :=
  (twistEdges b).getD i.val (0, 0)

def twistKeep (b : Bool) (t : Fin 15) (e : Fin 18) : Bool :=
  t.val != (twistEnds b e).1.val && t.val != (twistEnds b e).2.val

def twistActive (b : Bool) (t : Fin 15) : Finset (Fin 18) :=
  Finset.univ.filter fun e => twistKeep b t e = true

def twistIndex (t : Fin 15) (e : Fin 18) : Fin 18 :=
  if t.val < 2 then
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 16, 17, 15, 14, 13, 11, 12] e
  else e

theorem twistIndexInvolution : ∀ t e, twistIndex t (twistIndex t e) = e := by
  decide +kernel

def twistPerm (t : Fin 15) : Equiv.Perm (Fin 18) :=
  Function.Involutive.toPerm (twistIndex t) (twistIndexInvolution t)

theorem twistKeepIndex :
    ∀ t e, twistKeep false t e = twistKeep true t (twistIndex t e) := by
  decide +kernel

theorem twistActiveMap (t : Fin 15) :
    (twistActive false t).map (twistPerm t).toEmbedding = twistActive true t := by
  ext i
  constructor
  · intro hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (twistKeepIndex t e).symm.trans (Finset.mem_filter.mp he).2⟩
  · intro hi
    obtain ⟨e, rfl⟩ := (twistPerm t).surjective i
    exact Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (twistKeepIndex t e).trans (Finset.mem_filter.mp hi).2⟩, rfl⟩

theorem twistEndsList : ∀ b, List.ofFn (twistEnds b) = twistEdges b := by
  decide +kernel

end GraphReconstructionDeckAndAlgebraicSystems
