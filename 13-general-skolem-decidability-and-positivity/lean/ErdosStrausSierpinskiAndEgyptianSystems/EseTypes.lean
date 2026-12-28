module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSize
public import ErdosStrausSierpinskiAndEgyptianSystems.EseProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

def KindI (n x y z : ℕ) : Prop := n ∣ x ∧ n.Coprime y ∧ n.Coprime z
def KindII (n x y z : ℕ) : Prop := n.Coprime x ∧ n ∣ y ∧ n ∣ z

variable {k n x y z : ℕ}

theorem notAll (t : Triple k n x y z) (hk : 4 ≤ k)
    (dx : n ∣ x) (dy : n ∣ y) (dz : n ∣ z) : False := by
  have l := t.bound 1 1 1 (by simpa using Nat.le_of_dvd t.1 dx)
    (by simpa using Nat.le_of_dvd t.2.1 dy) (by simpa using Nat.le_of_dvd t.2.2.1 dz)
  omega

theorem atLeastOne (t : Triple k n x y z) (hp : Nat.Prime n) (hk : ¬ n ∣ k) :
    n ∣ x ∨ n ∣ y ∨ n ∣ z := by
  have v : n ∣ k*x*y*z := ⟨_,t.2.2.2⟩
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at v
  exact or_assoc.mp (Or.imp_left (fun h => Or.imp_left (fun g => g.resolve_left hk) h) v)

def EitherKind (n x y z : ℕ) := KindI n x y z ∨ KindII n x y z

theorem primeTypes (t : Triple k n x y z) (hp : Nat.Prime n) (hk : 4 ≤ k) (kn : ¬ n ∣ k) :
    EitherKind n x y z ∨ EitherKind n y z x ∨ EitherKind n z x y := by
  have ha := notAll t hk
  have hb := atLeastOne t hp kn
  unfold EitherKind KindI KindII
  simp only [hp.coprime_iff_not_dvd]
  by_cases a : n ∣ x <;> by_cases b : n ∣ y <;> by_cases c : n ∣ z <;> simp_all

end Ese
