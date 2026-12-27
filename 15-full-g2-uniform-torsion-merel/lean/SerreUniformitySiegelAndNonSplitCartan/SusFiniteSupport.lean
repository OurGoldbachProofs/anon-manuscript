import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem peelSupport (H : Subgroup IntegralGroup) (T : Finset Nat.Primes)
    (hop : ∀ g : IntegralGroup, (∀ p ∈ T, g p = 1) → g ∈ H)
    (g : IntegralGroup) (h : ∀ p ∈ T, Pi.mulSingle p (g p) ∈ H) : g ∈ H := by
  suffices ∀ U : Finset Nat.Primes, ∀ a : IntegralGroup,
      (∀ p ∈ T, p ∉ U → a p = 1) → (∀ p ∈ U, Pi.mulSingle p (a p) ∈ H) → a ∈ H by
    exact this T g (fun _ hp hn => (hn hp).elim) h
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun a ha _ => hop a fun p hp => ha p hp (by simp)
  | @insert p U _ ih =>
    intro a ha hm
    let b := Pi.mulSingle p (a p)
    have hb : b ∈ H := hm p (Finset.mem_insert_self _ _)
    have eq (q : Nat.Primes) (hne : q ≠ p) : (b⁻¹ * a) q = a q := by
      simp [b, Pi.mulSingle_eq_of_ne hne]
    have hr : b⁻¹ * a ∈ H := by
      apply ih
      · intro q hq hn
        by_cases hqp : q = p
        · subst q
          simp [b]
        · rw [eq q hqp]
          exact ha q hq (by simp [hqp, hn])
      · intro q hq
        have hqp : q ≠ p := by rintro rfl; contradiction
        rw [eq q hqp]
        exact hm q (Finset.mem_insert_of_mem hq)
    simpa using H.mul_mem hb hr

theorem tailOnly (H : Subgroup IntegralGroup) (S : Finset Nat.Primes)
    (hop : ∃ T : Finset Nat.Primes, ∀ g : IntegralGroup, (∀ p ∈ T, g p = 1) → g ∈ H)
    (loc : ∀ p ∉ S, ∀ g : LocalGroup p, Matrix.GeneralLinearGroup.det g = 1 →
      Pi.mulSingle p g ∈ H)
    (g : IntegralGroup) (hg : determinant g = 1) (hs : ∀ p ∈ S, g p = 1) : g ∈ H := by
  obtain ⟨T, ht⟩ := hop
  apply peelSupport H T ht
  intro p _
  by_cases hp : p ∈ S
  · rw [hs p hp, Pi.mulSingle_one]
    exact H.one_mem
  exact loc p hp (g p) (congrFun hg p)

end SerreUniformitySiegelAndNonSplitCartan
