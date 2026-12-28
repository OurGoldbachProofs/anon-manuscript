import MalleConjectureAndStackyTamagawaSystems.MstAbelianInertia

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {I : Type*} [Fintype I] {r : ℕ}

theorem detectUnitTerm (hr : Nat.Prime r) (a x : I → ℕ)
    (h : r.Coprime (∑ i, a i * x i)) :
    ∃ i, r.Coprime (a i) ∧ r.Coprime (x i) := by
  by_contra! hf
  apply (hr.coprime_iff_not_dvd.1 h)
  apply Finset.dvd_sum
  intro i _
  by_cases hi : r ∣ a i
  · exact dvd_mul_of_dvd_left hi _
  exact dvd_mul_of_dvd_right (hr.dvd_iff_not_coprime.2 (hf i (hr.coprime_iff_not_dvd.2 hi))) _

theorem singleFactorNecessary (hr : Nat.Prime r) {m : I → ℕ} {L t : ℕ}
    (h : abelianLift m L (r ^ (t+1))) : ∃ i, inertiaLift (m i) L (r ^ (t+1)) := by
  obtain ⟨a,x,hq,hx,hc⟩ := h
  have hd : r ∣ r ^ (t+1) := dvd_pow_self r (Nat.succ_ne_zero t)
  obtain ⟨i,ha,hi⟩ := detectUnitTerm hr a x (hc.of_dvd_left hd)
  exact ⟨i,(ha.pow_left _).dvd_of_dvd_mul_right (hq i),x i,hx i,hi.pow_left _⟩

end MalleConjectureAndStackyTamagawaSystems
