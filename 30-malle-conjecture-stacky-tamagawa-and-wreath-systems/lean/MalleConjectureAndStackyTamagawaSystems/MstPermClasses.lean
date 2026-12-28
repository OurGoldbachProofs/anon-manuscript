import MalleConjectureAndStackyTamagawaSystems.MstPermConjugation
import MalleConjectureAndStackyTamagawaSystems.MstPermTransitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Nonempty α] [DecidableEq β]
    {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)}

/-- Relative conjugacy of powers inside the displayed permutation subgroup. -/
def powerConjugate (A : Subgroup (Equiv.Perm α)) (g g' : Equiv.Perm α) (k : ℕ) : Prop :=
  ∃ u ∈ A, u * g ^ k * u⁻¹ = g'

theorem supported_powerConjugate_iff (hh : PermTransitive H) (y z : β)
    {g g' : Equiv.Perm α} (hg' : g' ≠ 1) (k : ℕ) :
    powerConjugate (blockGroup A H) (supportedPerm y g) (supportedPerm z g') k ↔
      powerConjugate A g g' k := by
  constructor
  · rintro ⟨_, ⟨f, h, hf, _, rfl⟩, he⟩
    rw [supportedPerm_pow, supportedPerm_conj] at he
    exact ⟨f y, hf y, (supportedPerm_unique hg' he.symm).2.symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h, hk, rfl⟩ := hh y z
    refine ⟨blockPerm (fun _ => u) h, blockPerm_mem (fun _ => hu) hk, ?_⟩
    rw [supportedPerm_pow, supportedPerm_conj]

omit [Nonempty α] in
theorem translation_pow [AddGroup α] (a : α) (k : ℕ) :
    Equiv.addLeft a ^ k = Equiv.addLeft (k • a) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, (translation_eq_one_iff _).mpr rfl]
  | succ k ih =>
    rw [pow_succ, ih, succ_nsmul]
    exact Equiv.Perm.ext fun x => (add_assoc _ _ x).symm

omit [Nonempty α] in
theorem translation_powerConjugate_iff [AddCommGroup α] (a b : α) (k : ℕ) :
    powerConjugate (translationGroup α) (Equiv.addLeft a) (Equiv.addLeft b) k ↔
      k • a = b := by
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, he⟩
    rw [translation_pow, mul_inv_eq_iff_eq_mul] at he
    have h := congrArg (fun g : Equiv.Perm α => g 0) he
    change c + (k • a + 0) = b + (c + 0) at h
    rw [add_zero, add_zero, add_comm b] at h
    exact add_left_cancel h
  · rintro rfl
    exact ⟨1, (translationGroup α).one_mem, by rw [one_mul, inv_one, mul_one, translation_pow]⟩

end MalleConjectureAndStackyTamagawaSystems
