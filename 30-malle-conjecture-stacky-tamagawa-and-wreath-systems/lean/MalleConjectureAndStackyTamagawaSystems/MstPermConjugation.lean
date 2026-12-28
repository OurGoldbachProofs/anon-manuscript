import MalleConjectureAndStackyTamagawaSystems.MstPermSupport
import MalleConjectureAndStackyTamagawaSystems.MstPermGroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [DecidableEq β]

/-- The extended permutation supported on one block. -/
def supportedPerm (y : β) (g : Equiv.Perm α) : Equiv.Perm (β × α) :=
  blockPerm (oneBlock y g) 1

theorem supportedPerm_mem {A : Subgroup (Equiv.Perm α)} (H : Subgroup (Equiv.Perm β))
    (y : β) {g : Equiv.Perm α} (hg : g ∈ A) : supportedPerm y g ∈ blockGroup A H :=
  blockPerm_mem (oneBlock_mem hg y) H.one_mem

theorem supportedPerm_mul (y : β) (g g' : Equiv.Perm α) :
    supportedPerm y g * supportedPerm y g' = supportedPerm y (g * g') := by
  rw [supportedPerm, supportedPerm, blockPerm_mul, one_mul, supportedPerm]
  congr 1
  funext z
  by_cases h : z = y <;> simp [oneBlock, h]

theorem supportedPerm_one (y : β) :
    supportedPerm y (1 : Equiv.Perm α) = 1 := by
  have he : oneBlock y (1 : Equiv.Perm α) = 1 := funext fun z => by simp [oneBlock]
  rw [supportedPerm, he, blockPerm_one]

theorem supportedPerm_pow (y : β) (g : Equiv.Perm α) (k : ℕ) :
    supportedPerm y g ^ k = supportedPerm y (g ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, supportedPerm_one]
  | succ k ih => rw [pow_succ, ih, supportedPerm_mul, pow_succ]

theorem supportedPerm_unique [Nonempty α] {g g' : Equiv.Perm α} {y z : β} (hg : g ≠ 1)
    (he : supportedPerm y g = supportedPerm z g') : y = z ∧ g = g' :=
  oneBlock_unique hg (blockPerm_injective he).1

theorem supportedPerm_conj (f : β → Equiv.Perm α) (h : Equiv.Perm β)
    (y : β) (g : Equiv.Perm α) :
    blockPerm f h * supportedPerm y g * (blockPerm f h)⁻¹ =
      supportedPerm (h y) (f y * g * (f y)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul, supportedPerm, supportedPerm,
    blockPerm_mul, blockPerm_mul, mul_one, one_mul]
  congr 1
  funext z
  by_cases hz : z = y
  · subst z
    simp [oneBlock, mul_assoc]
  · simp [oneBlock, hz]

theorem supportedPerm_commutator (h : Equiv.Perm β) (y : β) (g : Equiv.Perm α) :
    blockPerm 1 h * supportedPerm y g * (blockPerm 1 h)⁻¹ * (supportedPerm y g)⁻¹ =
      supportedPerm (h y) g * supportedPerm y g⁻¹ := by
  have hi : (supportedPerm y g)⁻¹ = supportedPerm y g⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [supportedPerm_mul, mul_inv_cancel, supportedPerm_one]
  rw [supportedPerm_conj, hi]
  simp

end MalleConjectureAndStackyTamagawaSystems
