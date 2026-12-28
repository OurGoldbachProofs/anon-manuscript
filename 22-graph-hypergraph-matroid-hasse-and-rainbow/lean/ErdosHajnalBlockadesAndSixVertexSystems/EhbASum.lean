import ErdosHajnalBlockadesAndSixVertexSystems.EhbAAPS
import Mathlib.Combinatorics.SimpleGraph.Sum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V W : Type} {H : SimpleGraph U} {J : SimpleGraph W}

/-- A missing edge gives an induced two-vertex empty graph. -/
def missingPair (G : SimpleGraph V) (x y : V) (h : x ≠ y) (ha : ¬ G.Adj x y) :
    SimpleGraph.Embedding (⊥ : SimpleGraph Bool) G where
  toFun b := if b then x else y
  inj' := by
    rintro (_|_) (_|_) <;> simp [h, h.symm]
  map_rel_iff' := by
    have hb : ¬ G.Adj y x := fun e => ha e.symm
    rintro (_|_) (_|_) <;> simp
    · exact hb
    · exact ha

theorem eh_emptyPair : HasEH (⊥ : SimpleGraph Bool) := by
  refine ⟨1, zero_lt_one, fun n G hf => ⟨Finset.univ, Or.inl ?_, ?_⟩⟩
  · intro x _ y _ hxy
    exact Classical.byContradiction (fun ha => hf ⟨missingPair G x y hxy ha⟩)
  · simp

theorem eh_edge : HasEH (⊤ : SimpleGraph Bool) := by
  simpa only [compl_bot] using eh_compl.mpr eh_emptyPair

theorem eh_subsingleton [Subsingleton U] (H : SimpleGraph U) : HasEH H := by
  apply eh_mono _ eh_emptyPair
  exact ⟨⟨fun _ => false, fun _ _ _ => Subsingleton.elim _ _⟩,
    fun {x y} => by simp [Subsingleton.elim x y]⟩

/-- The surviving vertex of the two-point template after the first substitution. -/
def otherPoint (U : Type) : {b : Bool // b ≠ false} ⊕ U :=
  .inl ⟨true, by decide⟩

def unionIntoSubst (H : SimpleGraph U) (J : SimpleGraph W) :
    SimpleGraph.Embedding (H.sum J)
      (subst (subst (⊥ : SimpleGraph Bool) false H) (otherPoint U) J) where
  toFun := Sum.map (fun u => ⟨.inr u, by simp [otherPoint]⟩) id
  inj' := by
    rintro (u|x) (v|y) <;> simp
    exact fun h => Sum.inr.inj (congrArg Subtype.val h)
  map_rel_iff' := by
    rintro (u|x) (v|y) <;> first | rfl | (change False ↔ (false = true); decide)

theorem eh_sum [Finite U] (hH : HasEH H) (hJ : HasEH J) : HasEH (H.sum J) :=
  eh_mono (unionIntoSubst H J) (eh_subst (otherPoint U) (eh_subst false eh_emptyPair hH) hJ)

/-- Complete join: all edges across the partition, original edges within parts. -/
def join (H : SimpleGraph U) (J : SimpleGraph W) : SimpleGraph (U ⊕ W) :=
  (Hᶜ.sum Jᶜ)ᶜ

theorem eh_join [Finite U] (hH : HasEH H) (hJ : HasEH J) : HasEH (join H J) :=
  eh_compl.mpr (eh_sum (eh_compl.mpr hH) (eh_compl.mpr hJ))

end Ehb
