import MalleConjectureAndStackyTamagawaSystems.MstPermEquivariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β]

theorem permIndex_prodCongr (g : Equiv.Perm α) (h : Equiv.Perm β) :
    (permIndex (Equiv.prodCongr g h) : ℚ) =
      ∑ x, ∑ y, cycleShare (Nat.lcm (Function.minimalPeriod g x) (Function.minimalPeriod h y)) := by
  rw [permIndex_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg cycleShare (Function.minimalPeriod_prodMap g h (x, y))

theorem permOrbitCount_prodCongr (g : Equiv.Perm α) (h : Equiv.Perm β) :
    (permOrbitCount (Equiv.prodCongr g h) : ℚ) = ∑ x, ∑ y,
      ((Nat.lcm (Function.minimalPeriod g x) (Function.minimalPeriod h y) : ℕ) : ℚ)⁻¹ := by
  rw [permOrbitCount_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun n : ℕ => (n : ℚ)⁻¹) (Function.minimalPeriod_prodMap g h (x, y))

theorem permIndex_prod_swap (g : Equiv.Perm α) (h : Equiv.Perm β) :
    permIndex (Equiv.prodCongr g h) = permIndex (Equiv.prodCongr h g) :=
  permIndex_transport (Equiv.prodComm β α) fun _ => rfl

theorem permIndex_prod_one (g : Equiv.Perm α) :
    permIndex (Equiv.prodCongr g (1 : Equiv.Perm β)) = Fintype.card β * permIndex g := by
  apply Nat.cast_injective (R := ℚ)
  rw [permIndex_prodCongr, Nat.cast_mul, permIndex_sum, Finset.mul_sum]
  simp

end MalleConjectureAndStackyTamagawaSystems
