import SerreConjectureIITrialityAndExceptional.SctCentralQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Five

open scoped Fin.CommRing
variable {K : Type} [Field K]
variable (z : K)

theorem uniqueMono (h : IsPrimitiveRoot z 5) {a b c d e f : I}
    (m : mono z a b c = mono z d e f) : a = d ∧ b = e ∧ c = f := by
  have n : phase z c ≠ 0 := pow_ne_zero _ (h.ne_zero (by decide))
  have eq := congrArg (fun A : Mat K => A a 0) m
  simp [mono] at eq
  have ad : a = d := by by_contra ne; simp [ne,n] at eq
  subst d
  simp at eq
  have cf := phaseFaithful z h eq
  subst f
  have s := congrArg (fun A : Mat K => A (1+a) 1) m
  simp [mono] at s
  exact ⟨rfl,add_right_cancel (phaseFaithful z h s),rfl⟩

theorem faithful (h : IsPrimitiveRoot z 5) : Function.Injective (image z h.pow_eq_one) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ eq
  obtain ⟨k,hk⟩ := Quotient.exact eq
  simp only [lift,twist,scalePhase z h.pow_eq_one,Prod.mk.injEq] at hk
  obtain ⟨rfl,rfl,hc⟩ := uniqueMono z h hk.1
  have hz := (uniqueMono z h hk.2).2.2
  have zero : k = 0 := (show ∀ i : I, 0 = 3*i+0 → i = 0 by decide) k hz
  rw [zero,zero_add] at hc
  rw [hc]

theorem cardinal (h : IsPrimitiveRoot z 5) : (Set.range (image z h.pow_eq_one)).ncard = 125 := by
  rw [Set.ncard_range_of_injective (faithful z h)]
  simp [Triple,I]

theorem generators (v : Triple) :
    v = v.1 • ((1,0,0) : Triple) + v.2.1 • ((0,1,0) : Triple) + v.2.2 • ((0,0,1) : Triple) := by
  ext <;> simp

theorem exponent (v : Triple) : (5 : ℕ) • v = 0 := by
  ext <;> simp

theorem obstructLift (h : IsPrimitiveRoot z 5) :
    lift z (0,1,0) * lift z (1,0,0) ≠ lift z (1,0,0) * lift z (0,1,0) := by
  intro eq
  have g := congrArg Prod.fst eq
  simp [lift,product z h.pow_eq_one] at g
  have t := (uniqueMono z h g).2.2
  contradiction

end SerreConjectureIITrialityAndExceptional.Five
