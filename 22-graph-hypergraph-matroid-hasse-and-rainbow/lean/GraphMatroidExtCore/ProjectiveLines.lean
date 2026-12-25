import GraphMatroidExtCore.LatticeCompression

namespace GraphMatroidExt
open MulAction Finset
open scoped Classical

variable {G : Type*} [Group G] [Finite G]

theorem lineCount {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (E : Subgroup G) (lines : Finset (Subgroup G))
    (he : Nat.card E = p^2) (hl : ∀ H, H ∈ lines ↔ Nat.card H = p)
    (inside : ∀ H ∈ lines, H ≤ E) (hc : lines.card = p+1)
    (K : Subgroup G) :
    ((lines.filter (· ≤ K)).card : ℤ) =
      (if K = ⊥ then 0 else 1) + (if E ≤ K then (p : ℤ) else 0) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hn : E ≠ ⊥ := fun eq => by
    have hh := Subgroup.card_eq_one.mpr eq
    have h := hp.one_lt
    nlinarith
  by_cases hk : K = ⊥
  · subst K
    have hz : lines.filter (· ≤ (⊥ : Subgroup G)) = ∅ := by
      ext H
      simp [hl, and_comm]
      rintro rfl
      exact fun heq => hp.ne_one (heq.symm.trans (Subgroup.card_eq_one.mpr rfl))
    rw [hz]
    simp [hn]
  by_cases inc : E ≤ K
  · have eq : lines.filter (· ≤ K) = lines := filter_true_of_mem (fun H h => (inside H h).trans inc)
    simp [hk,inc,eq,hc,add_comm]
  have hd : p ∣ Nat.card K := (hG.to_subgroup K).card_eq_or_dvd.resolve_left
    (mt Subgroup.card_eq_one.mp hk)
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p hd
  let L := Subgroup.zpowers (a : G)
  have hL : Nat.card L = p := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe a).trans ha)
  have h1 : L ≤ K := Subgroup.zpowers_le.mpr a.property
  have h2 : L ≤ E := inside L ((hl _).mpr hL)
  have hh : E ⊓ K = L := by
    have hdv := (Subgroup.subgroupOf (E ⊓ K) E).card_subgroup_dvd_card
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv,he] at hdv
    obtain ⟨i,hi,eq⟩ := (Nat.dvd_prime_pow hp).mp hdv
    have neq : i ≠ 2 := by
      intro ei
      have ee : E ⊓ K = E := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [eq,ei,he])
      exact inc (inf_eq_left.mp ee)
    symm
    exact Subgroup.eq_of_le_of_card_ge (le_inf h2 h1) (by
      rw [eq,hL]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · simpa using hp.one_le
      · simp)
  have filt : lines.filter (· ≤ K) = {L} := by
    ext H
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨a1,a2⟩
      have hle : H ≤ L := hh ▸ le_inf (inside H a1) a2
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [hL,(hl _).mp a1])
    · rintro rfl
      exact ⟨(hl _).mpr hL,h1⟩
  simp [hk,inc,filt]

end GraphMatroidExt
