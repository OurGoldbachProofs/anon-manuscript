module

public import EffectiveMordellLangAndChabauty.PadicGlobal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open scoped Classical

/-- Stoll's aggregate correction Δ for s residue disks with total
vanishing order at most D. The recurrence also works at p = 2. -/
def deltaBudget (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, D => (Finset.range (D + 1)).sup fun m ↦
      diskDelta p m + deltaBudget p s (D - m)

variable {p D s m : ℕ} {Y : Type*}

theorem deltaStep (p s : ℕ) (hm : m ≤ D) :
    diskDelta p m + deltaBudget p s (D - m) ≤ deltaBudget p (s + 1) D := by
  rw [deltaBudget]
  exact Finset.le_sup (f := fun i ↦ diskDelta p i + deltaBudget p s (D - i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

theorem deltaBudget_upper (p : ℕ) (T : Finset Y) (a : Y → ℕ)
    (ha : ∑ y ∈ T, a y ≤ D) :
    ∑ y ∈ T, diskDelta p (a y) ≤ deltaBudget p T.card D := by
  induction T using Finset.induction_on generalizing D with
  | empty => simp
  | @insert y T hy ih =>
    rw [Finset.sum_insert hy] at ha
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy]
    exact (Nat.add_le_add_left (ih (D := D - a y) (by omega)) _).trans
      (deltaStep p T.card (by omega))

/-- Attainment as an arithmetic optimization over the specified budget.
No geometric realization of a maximizing assignment is asserted. -/
theorem deltaBudget_attained (p D : ℕ) (T : Finset Y) :
    ∃ a : Y → ℕ, (∑ y ∈ T, a y) ≤ D ∧
      ∑ y ∈ T, diskDelta p (a y) = deltaBudget p T.card D := by
  induction T using Finset.induction_on generalizing D with
  | empty => exact ⟨fun _ ↦ 0, by simp [deltaBudget]⟩
  | @insert y T hy ih =>
    obtain ⟨i, hi, hbest⟩ := Finset.exists_mem_eq_sup (Finset.range (D + 1)) (by simp)
      (fun i ↦ diskDelta p i + deltaBudget p T.card (D - i))
    have hi' : i ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨a, ha, hb⟩ := ih (D - i)
    let b := Function.update a y i
    have he : ∀ z ∈ T, b z = a z := by
      intro z hz
      exact Function.update_of_ne (show z ≠ y from fun e ↦ hy (e ▸ hz)) i a
    refine ⟨b, ?_, ?_⟩
    · rw [Finset.sum_insert hy, show b y = i by simp [b], Finset.sum_congr rfl he]
      change T.sum a ≤ D - i at ha
      omega
    · rw [Finset.sum_insert hy, show b y = i by simp [b],
        Finset.sum_congr rfl (fun z hz ↦ congrArg (diskDelta p) (he z hz)), hb,
        Finset.card_insert_of_notMem hy, deltaBudget, hbest]

theorem deltaBudget_odd (hp : 2 < p) (s D : ℕ) :
    deltaBudget p s D ≤ D / (p - 2) := by
  obtain ⟨a, ha, hd⟩ := deltaBudget_attained p D (Finset.univ : Finset (Fin s))
  rw [Finset.card_univ, Fintype.card_fin] at hd
  rw [← hd, Nat.le_div_iff_mul_le (by omega : 0 < p - 2), Nat.mul_comm]
  exact (deltaSum_mul p a).trans ha

theorem deltaBudget_zeroOrder (s : ℕ) : deltaBudget 2 s 0 = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h : diskDelta 2 0 = 1 := by decide +kernel
    rw [deltaBudget]
    simp [h, ih, Nat.add_comm]

theorem deltaBudget_three (s : ℕ) : deltaBudget 3 (s + 2) 2 = 2 := by
  have hub : deltaBudget 3 (s + 2) 2 ≤ 2 := deltaBudget_odd (p := 3) (by decide) _ _
  apply Nat.le_antisymm hub
  have h₁ := deltaStep 3 s (m := 1) (D := 1) (by decide)
  have h₂ := deltaStep 3 (s + 1) (m := 1) (D := 2) (by decide)
  have h : diskDelta 3 1 = 1 := by decide +kernel
  change diskDelta 3 1 + deltaBudget 3 (s + 1) 1 ≤ deltaBudget 3 (s + 2) 2 at h₂
  omega

/-- The divisibility test underlying δ can be stronger than the
inequality between the power of the prime and the denominator. -/
theorem crudeCorrectionStrict :
    3 ^ 1 ≤ 2 + 1 + 1 ∧ diskDelta 3 2 = 0 ∧ deltaBudget 3 1 2 = 1 := by
  decide +kernel

variable {X : Type*} [Fintype Y] {g r w : ℕ} [Fact p.Prime]

theorem chabautyBudget (C : ChabautyCharts p g r w X Y) (hr : r < g)
    (hD : ∑ y, baseOrder C y ≤ D) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + D + deltaBudget p (Fintype.card Y) D := by
  obtain ⟨hfin, hc⟩ := chabautyExact C hr
  have hδ := deltaBudget_upper p Finset.univ (baseOrder C) hD
  rw [Finset.card_univ] at hδ
  exact ⟨hfin, hc.trans (Nat.add_le_add (Nat.add_le_add_left hD _) hδ)⟩

theorem stollBudget (C : ChabautyCharts p g r w X Y) (hr : r < g) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + 2 * r + deltaBudget p (Fintype.card Y) (2 * r) :=
  chabautyBudget C hr (baseDegree C hr)

theorem colemanBudget (C : ChabautyCharts p g r w X Y) (hr : r < g) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + (2 * g - 2) +
      deltaBudget p (Fintype.card Y) (2 * g - 2) :=
  chabautyBudget C hr ((baseDegree C hr).trans (by omega))

#print axioms deltaStep
#print axioms deltaBudget_upper
#print axioms deltaBudget_attained
#print axioms deltaBudget_odd
#print axioms deltaBudget_zeroOrder
#print axioms deltaBudget_three
#print axioms crudeCorrectionStrict
#print axioms chabautyBudget
#print axioms stollBudget
#print axioms colemanBudget

end
end EffectiveMordellLangAndChabauty
