import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

def fixedClass (q : ℕ) (c : ConjClasses G) : Prop :=
  ∀ x ∈ c.carrier, IsConj x (x ^ q)

theorem fixedClassAt (q : ℕ) (x : G) :
    fixedClass q (ConjClasses.mk x) ↔ IsConj x (x ^ q) := by
  constructor
  · exact fun h => h x (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
  · intro h y hy
    have hyx := ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hy)
    exact (hyx.trans h).trans (hyx.symm.pow q)

theorem fixedByConjugator (q : ℕ) (x f : G) (hf : f * x * f⁻¹ = x ^ q) :
    fixedClass q (ConjClasses.mk x) :=
  (fixedClassAt _ _).2 (isConj_iff.mpr ⟨f,hf⟩)

def transport (x y : G) := {f : G // f * x * f⁻¹ = y}

theorem transportEmpty (q : ℕ) (x : G) (h : ¬fixedClass q (ConjClasses.mk x)) :
    IsEmpty (transport x (x ^ q)) :=
  ⟨fun f => h (fixedByConjugator _ _ _ f.property)⟩

end MalleConjectureAndStackyTamagawaSystems
