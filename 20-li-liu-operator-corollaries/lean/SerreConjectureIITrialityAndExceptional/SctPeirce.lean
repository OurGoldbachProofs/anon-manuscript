import SerreConjectureIITrialityAndExceptional.SctHermitian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Herm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


def first (K V : Type) [Field K] [AddCommGroup V] : H K V := ((1,0,0),0,0,0)

def cross (p q r : K) (X Y : H K V) :=
  sharp S p q r (X+Y) - sharp S p q r X - sharp S p q r Y

def U (p q r : K) (X Y : H K V) :=
  trace S p q r X Y • X - cross S p q r (sharp S p q r X) Y

theorem zeroes :
    S.n 0 = 0 ∧ (∀ x, S.mul 0 x = 0) ∧ (∀ y, S.b 0 y = 0) := by
  refine ⟨?_,fun x => ?_,fun y => ?_⟩
  · simpa using S.quad 0 0
  · simpa using S.smulL 0 0 x
  · simpa using S.scale 0 0 y

theorem rankOne (p q r : K) :
    sharp S p q r (first K V) = 0 ∧ norm S p q r (first K V) = 0 ∧
    trace S p q r (first K V) (first K V) = 1 := by
  obtain ⟨n,m,b⟩ := zeroes S
  simp [sharp, norm, cubic, first, off, trace, n, m, b]

theorem projection (p q r : K) (Y : H K V) :
    U S p q r (first K V) Y = Y.1.1 • first K V := by
  obtain ⟨n,m,b⟩ := zeroes S
  have hz : sharp S p q r 0 = 0 := by
    simp [sharp, off, n, m]
  rw [U, cross, (rankOne S p q r).1, hz, zero_add, sub_zero, sub_self, sub_zero]
  simp [trace, first, b]

theorem primitive (p q r : K) :
    U S p q r (first K V) (first K V) = first K V ∧
    Set.range (U S p q r (first K V)) = K ∙ first K V := by
  constructor
  · rw [projection]
    exact one_smul K _
  ext Y
  rw [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨_,(projection S p q r X).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨((c,0,0),0,0,0),projection S p q r _⟩

end SerreConjectureIITrialityAndExceptional.Herm
