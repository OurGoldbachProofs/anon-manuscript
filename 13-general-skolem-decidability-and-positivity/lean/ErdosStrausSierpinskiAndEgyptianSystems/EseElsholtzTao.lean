module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCoordinates
public import ErdosStrausSierpinskiAndEgyptianSystems.EseTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k n x y z : ℕ}

theorem liftI (hn : 0 < n) (h : Triple k n x y z) (t : KindI n x y z) :
    ∃ a b c d e f, Lift k n 1 x y z a b c d e f := by
  obtain ⟨⟨u,rfl⟩,hy,hz⟩ := t
  have H : Triple k (n*1) (u*n) (y*1) (z*1) := by simpa only [mul_one,mul_comm u] using h
  simpa only [mul_one,mul_comm u] using
    normalLift hn (by decide : 0 < 1) (Nat.coprime_one_right u) hy.symm hz.symm H

theorem liftII (hn : 0 < n) (h : Triple k n x y z) (t : KindII n x y z) :
    ∃ a b c d e f, Lift k 1 n x y z a b c d e f := by
  obtain ⟨hx,⟨u,rfl⟩,⟨v,rfl⟩⟩ := t
  have H : Triple k (1*n) (x*1) (u*n) (v*n) := by
    simpa only [one_mul,mul_one,mul_comm u,mul_comm v] using h
  simpa only [mul_one,mul_comm u,mul_comm v] using
    normalLift (by decide : 0 < 1) hn hx.symm (Nat.coprime_one_right u) (Nat.coprime_one_right v) H

def Chart (k n x y z : ℕ) : Prop :=
  (∃ a b c d e f, Lift k n 1 x y z a b c d e f) ∨
  (∃ a b c d e f, Lift k 1 n x y z a b c d e f)

theorem classify (hn : 0 < n) (h : Triple k n x y z) (t : EitherKind n x y z) :
    Chart k n x y z :=
  t.imp (liftI hn h) (liftII hn h)

theorem elsholtzTao (hp : n.Prime) (hk : 4 ≤ k) (kn : ¬ n ∣ k) (h : Triple k n x y z) :
    Chart k n x y z ∨ Chart k n y z x ∨ Chart k n z x y := by
  rcases primeTypes h hp hk kn with t|t|t
  · exact Or.inl (classify hp.pos h t)
  · exact Or.inr (Or.inl (classify hp.pos h.rot t))
  · exact Or.inr (Or.inr (classify hp.pos h.rot.rot t))

theorem oddPrimeFour (hp : n.Prime) (h2 : n ≠ 2) (h : Triple 4 n x y z) :
    Chart 4 n x y z ∨ Chart 4 n y z x ∨ Chart 4 n z x y := by
  apply elsholtzTao hp (by decide) _ h
  intro d
  have d2 : n ∣ 2 := hp.dvd_of_dvd_pow (n:=2) (by exact d)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d2)

end Ese
