import GraphMatroidZenithCore.LatinOrbit

/-! Independent rotations of k row and k column blocks. -/
namespace GraphMatroidZenith
open Finset

abbrev LongStep (p k : ℕ) := Fin k → ZMod p
abbrev LongRot (p k : ℕ) := LongStep p k × LongStep p k

variable {p k : ℕ} [Fact p.Prime]

theorem longStep_card : Fintype.card (LongStep p k) = p ^ k := by
  simp [LongStep, ZMod.card]

theorem longRot_card : Fintype.card (LongRot p k) = p ^ (2*k) := by
  rw [Fintype.card_prod, longStep_card, two_mul, pow_add]

/-- A nontrivial stabilizer of order p^(j+1) has a nonzero element fixing at
least j whole row blocks if its projection to the row group is injective. -/
theorem longStill (S : AddSubgroup (LongRot p k)) {j : ℕ}
    (hS : Nat.card S = p ^ (j+1)) (hz : ∀ g ∈ S, g.1 = 0 → g = 0) :
    ∃ g ∈ S, g ≠ 0 ∧ j ≤ (univ.filter (fun i => g.1 i = 0)).card := by
  classical
  have hp := (Fact.out : p.Prime)
  rw [Nat.card_eq_fintype_card] at hS
  have hu : j + 1 ≤ k := by
    rw [← Nat.pow_le_pow_iff_right hp.one_lt, ← hS, ← longStep_card]
    apply Fintype.card_le_of_injective (fun g : S => g.val.1)
    intro g h he
    exact Subtype.ext (sub_eq_zero.mp (hz _ (S.sub_mem g.property h.property)
      (sub_eq_zero.mpr he)))
  let f : Fin j → Fin k := Fin.castLE (by omega)
  let proj (g : S) : LongStep p j := fun i => g.val.1 (f i)
  have hn : ¬ Function.Injective proj := by
    intro hi
    have h := Fintype.card_le_of_injective _ hi
    rw [longStep_card, hS, Nat.pow_le_pow_iff_right hp.one_lt] at h
    omega
  obtain ⟨a,b,he,hne⟩ := Function.not_injective_iff.mp hn
  refine ⟨a.val - b.val, S.sub_mem a.property b.property,
    sub_ne_zero.mpr (fun e => hne (Subtype.ext e)), ?_⟩
  rw [← Fintype.card_fin j, ← card_univ]
  apply card_le_card_of_injOn f
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mpr (congrFun he i)⟩
  · exact (Fin.castLE_injective _).injOn

theorem longOrbitSum {X : Type*} [Fintype X] (act : LongRot p k → X → X) (w : X → ℤ) (t : ℕ)
    (hz : ∀ x, act 0 x = x) (ha : ∀ g h x, act (g+h) x = act g (act h x))
    (hw : ∀ g x, w (act g x) = w x)
    (hf : ∀ x, (p : ℤ) ^ t ∣ w x)
    (hs : ∀ x g, act g x = x → g ≠ 0 →
      (p : ℤ) ^ (t + (univ.filter (fun j => g.1 j = 0)).card + 1) ∣ w x)
    (h₃ : ∀ x g, act g x = x → g ≠ 0 → g.1 = 0 → w x = 0) :
    (p : ℤ) ^ (2*k+t) ∣ ∑ x, w x := by
  apply latinByOrbit act _ _ hz ha hw
  intro x S hS n he
  rw [longRot_card] at he
  have hp := (Fact.out : p.Prime)
  by_cases hx : w x = 0
  · simp [hx]
  obtain ⟨r,hr,h⟩ := (Nat.dvd_prime_pow hp).mp (show Nat.card S ∣ p ^ (2*k) from
    ⟨n, he.symm.trans (mul_comm _ _)⟩)
  have hn : n = p ^ (2*k-r) := by
    apply Nat.mul_right_cancel (pow_pos hp.pos r)
    rw [← h, he, h, ← pow_add, Nat.sub_add_cancel hr]
  have hw' : (p : ℤ) ^ (t+r) ∣ w x := by
    cases r with
    | zero => exact hf _
    | succ j =>
      obtain ⟨g,hg,hne,hj⟩ := longStill S h (fun v hv hv' =>
        by_contra fun hne => hx (h₃ x v ((hS _).mp hv) hne hv'))
      exact dvd_trans (pow_dvd_pow _ (by omega)) (hs x g ((hS _).mp hg) hne)
  rw [hn, Nat.cast_pow, show 2*k+t = 2*k-r+(t+r) by omega, pow_add]
  exact mul_dvd_mul_left _ hw'

end GraphMatroidZenith
