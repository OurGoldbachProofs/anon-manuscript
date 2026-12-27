import SerreConjectureIITrialityAndExceptional.SctElementaryFive
import SerreConjectureIITrialityAndExceptional.SctCentralizer
import SerreConjectureIITrialityAndExceptional.SctExteriorBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Five

open scoped Fin.CommRing
variable {K : Type} [Field K]
variable (z : K)

abbrev Adj (K : Type) [Field K] := ↥(sl K) × ↥(sl K) × (Label → K)

theorem dimAdj : Module.finrank K (Adj K) = 248 := by
  simp [Adj,Module.finrank_prod,dimSL,Label,I]

def fixed : Submodule K (Adj K) where
  carrier := {x | ∀ v : Triple,
    (lift z v).1 * x.1.val = x.1.val * (lift z v).1 ∧
    (lift z v).2 * x.2.1.val = x.2.1.val * (lift z v).2 ∧ act z v x.2.2 = x.2.2}
  zero_mem' := by
    intro v
    simp [act,funext_iff]
  add_mem' := by
    intro x y hx hy v
    obtain ⟨f,g,h⟩ := hx v
    obtain ⟨u,w,l⟩ := hy v
    refine ⟨by simp [mul_add,add_mul,f,u],by simp [mul_add,add_mul,g,w],?_⟩
    funext j
    exact (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun h j) (congrFun l j))
  smul_mem' := by
    intro c x hx v
    obtain ⟨f,g,h⟩ := hx v
    refine ⟨by simp [f],by simp [g],?_⟩
    funext j
    simp only [Prod.smul_snd,act,Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm, show _ * _ = x.2.2 j from congrFun h j]

theorem fixedZero [NeZero (5 : K)] (h : IsPrimitiveRoot z 5) : fixed z = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have shift := hx (1,0,0)
  have clock := hx (0,1,0)
  have a : x.1 = 0 := noCentralizer z h 1 (by simp [Function.Injective]) _ shift.1 clock.1
  have b : x.2.1 = 0 := noCentralizer z h 3 (by
    change ∀ ⦃i j : I⦄, 3*i = 3*j → i = j
    decide) _ shift.2.1 clock.2.1
  have c : x.2.2 = 0 := vanish z h _ (hx (0,0,1)).2.2
  change x = 0
  exact Prod.ext a (Prod.ext b c)

theorem noCartan [NeZero (5 : K)] (h : IsPrimitiveRoot z 5) :
    Module.finrank K (fixed z) = 0 ∧
    ¬ ∃ T : Submodule K (Adj K), Module.finrank K T = 8 ∧ T ≤ fixed z := by
  rw [fixedZero z h]
  constructor
  · simp
  rintro ⟨T,ht,g⟩
  rw [eq_bot_iff.mpr g] at ht
  simp at ht

end SerreConjectureIITrialityAndExceptional.Five
