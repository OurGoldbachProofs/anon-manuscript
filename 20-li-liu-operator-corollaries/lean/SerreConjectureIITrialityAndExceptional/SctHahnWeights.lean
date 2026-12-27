import SerreConjectureIITrialityAndExceptional.SctSymbolTensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Twisted

open HahnSeries


abbrev Gamma := Lex (Fin 3 → ℤ)
abbrev FieldOfSeries := HahnSeries Gamma Residue
abbrev Model := Slot → FieldOfSeries

def degree (i : Slot) : Gamma := toLex ![i.1.val,i.2.1.val,i.2.2.val]

def triple (a : Gamma) := a+a+a

def third (a : Gamma) : Gamma := toLex fun k => ofLex a k / 3

theorem cancel (a : Gamma) : third (triple a) = a := by
  apply ofLex.injective
  funext k
  change (ofLex (a+a+a) k / 3) = ofLex a k
  simp only [ofLex_add, Pi.add_apply]
  omega

noncomputable def wt (x : Model) (i : Slot) := degree i + triple (x i).order

theorem distinct (x : Model) : Function.Injective (wt x) := by
  intro i j h
  have l (k : Fin 3) := congrFun (congrArg ofLex h) k
  have a := l 0
  have b := l 1
  have c := l 2
  simp only [wt,degree,triple,ofLex_add,ofLex_toLex,Pi.add_apply] at a b c
  simp at a b c
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem dimension : Module.finrank FieldOfSeries Model = 27 := by
  simp [Model,Slot]

end SerreConjectureIITrialityAndExceptional.Twisted
