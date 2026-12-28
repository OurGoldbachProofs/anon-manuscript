import MalleConjectureAndStackyTamagawaSystems.MstLiftMaximum
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {I : Type*} [Fintype I]

/-- Coordinates of a character and of the image of a tame generator. -/
def abelianLift (m : I → ℕ) (L d : ℕ) : Prop :=
  ∃ a x : I → ℕ, (∀ i, d ∣ m i * a i) ∧ (∀ i, m i ∣ L * x i) ∧
    Nat.Coprime d (∑ i, a i * x i)

theorem abelianLiftDown {m : I → ℕ} {L d e : ℕ} (h : abelianLift m L d) (he : e ∣ d) :
    abelianLift m L e := by
  obtain ⟨a,x,hq,hx,hc⟩ := h
  exact ⟨a,x,fun i => he.trans (hq i),hx,hc.of_dvd_left he⟩

theorem factorLift {m : I → ℕ} {L d : ℕ} (j : I) (h : inertiaLift (m j) L d) :
    abelianLift m L d := by
  classical
  obtain ⟨hd,y,hy,hc⟩ := h
  refine ⟨fun i => if j = i then 1 else 0,fun i => if j = i then y else 0,?_,?_,?_⟩
  · intro i
    by_cases hi : j = i
    · subst i
      simpa using hd
    · simp [hi]
  · intro i
    by_cases hi : j = i
    · subst i
      simpa using hy
    · simp [hi]
  · simpa [ite_mul] using hc

end MalleConjectureAndStackyTamagawaSystems
