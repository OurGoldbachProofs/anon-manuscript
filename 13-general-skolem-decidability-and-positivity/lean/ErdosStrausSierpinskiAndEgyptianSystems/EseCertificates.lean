module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseDivisor
public import ErdosStrausSierpinskiAndEgyptianSystems.EseScaling
public import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- A certificate works on an entire progression, even for composite inputs. -/
def Covered (k m r : ℕ) : Prop := ∀ {n : ℕ}, 0 < n → Nat.ModEq m n r → Sol k n

def FilterSound (k h q : ℕ) (F : List ℕ) : Prop :=
  ∀ {n : ℕ}, 0 < n → n % h = 1 → n % q ∈ F → Sol k n

variable {k m r n h q : ℕ}

theorem merge (hr : r % h = 1) (co : h.Coprime q) (a : n % h = 1)
    (b : n % q = r % q) : Nat.ModEq (h*q) n r :=
  (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨a.trans hr.symm,b⟩

theorem filterStep {u : ℕ} (hn : 0 < n) (co : h.Coprime q) (a : n % h = 1)
    (b : n % q = u) (r : ℕ) (hr : r % h = 1) (ur : r % q = u)
    (c : Covered k (h*q) r) : Sol k n :=
  c hn (merge hr co a (b.trans ur.symm))

theorem byResidue (hn : 0 < n) (c : Covered k m r) (e : n % m = r) :
    Sol k n := by
  apply c hn
  subst r
  exact (Nat.mod_mod n m).symm

theorem zeroRow (h : Sol k q) : Covered k q 0 :=
  fun hn g => h.lift hn (Nat.modEq_zero_iff_dvd.mp g)

end Ese
