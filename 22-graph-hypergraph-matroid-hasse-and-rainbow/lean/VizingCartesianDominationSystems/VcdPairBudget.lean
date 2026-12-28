import VizingCartesianDominationSystems.VcdExtract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Tariff (k b : ℕ) : Prop := ∀ S, k * cost G S ≤ S.card + b

theorem pair_tariff : Tariff G 2 (rho G) := pairs G

omit [Fintype V] in
theorem single_tariff : Tariff G 1 0 := fun S => by simpa using cost_card G S

theorem tariff_bill {k b : ℕ} (ht : Tariff G k b) (A : Finset V) :
    k * gamma G ≤ k * A.card + (missed G A).card + b := by
  have h := Nat.mul_le_mul_left k (extend_cost G A)
  rw [Nat.mul_add] at h
  have := ht (missed G A)
  omega

end VizingCartesianDominationSystems
