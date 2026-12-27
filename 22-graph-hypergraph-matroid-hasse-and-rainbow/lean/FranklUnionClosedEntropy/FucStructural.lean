import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

variable {α : Type*} [DecidableEq α]

def covers (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  F.filter fun A => S ⊆ A

def avoids (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  F.filter fun A => Disjoint S A

def degree (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter fun A => x ∈ A).card

theorem avoid_injection {F : Finset (Finset α)} {S : Finset α}
    (hu : ∀ A ∈ F, A ∪ S ∈ F) :
    (avoids F S).card ≤ (covers F S).card := by
  apply Finset.card_le_card_of_injOn (fun A => A ∪ S)
  · intro A hA
    exact Finset.mem_filter.mpr ⟨hu A (Finset.mem_filter.mp hA).1, Finset.subset_union_right⟩
  · intro A hA B hB heq
    have ha := Finset.disjoint_left.mp (Finset.mem_filter.mp hA).2
    have hb := Finset.disjoint_left.mp (Finset.mem_filter.mp hB).2
    ext x
    constructor
    · intro h
      have hu' : x ∈ A ∪ S := Finset.mem_union.mpr (.inl h)
      rw [show A ∪ S = B ∪ S from heq] at hu'
      exact (Finset.mem_union.mp hu').resolve_right (fun hx => ha hx h)
    · intro h
      have hu' : x ∈ B ∪ S := Finset.mem_union.mpr (.inl h)
      rw [← show A ∪ S = B ∪ S from heq] at hu'
      exact (Finset.mem_union.mp hu').resolve_right (fun hx => hb hx h)

theorem incidence_sum (F : Finset (Finset α)) (S : Finset α) :
    ∑ x ∈ S, degree F x = ∑ A ∈ F, (S ∩ A).card := by
  simp only [degree, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.card_filter]
  congr 1

theorem degree_witness {F : Finset (Finset α)} {S : Finset α} (hne : S.Nonempty) :
    ∃ x ∈ S, (∑ A ∈ F, (S ∩ A).card) ≤ S.card * degree F x := by
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image S (degree F) hne
  refine ⟨x,hx,?_⟩
  rw [← incidence_sum]
  exact Finset.sum_le_card_nsmul S (degree F) _ hm

theorem insertion_half (F : Finset (Finset α)) (x : α)
    (h : ∀ A ∈ F, insert x A ∈ F) : F.card ≤ 2 * degree F x := by
  have hc := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  have hi : (F.filter fun A => x ∉ A).card ≤ degree F x := by
    unfold degree
    apply Finset.card_le_card_of_injOn (insert x)
    · intro A hA
      exact Finset.mem_filter.mpr ⟨h A (Finset.mem_filter.mp hA).1, Finset.mem_insert_self ..⟩
    · intro A hA B hB he
      have ha := (Finset.mem_filter.mp hA).2
      have hb := (Finset.mem_filter.mp hB).2
      have hev := congrArg (fun T : Finset α => T.erase x) he
      simpa [Finset.erase_insert ha, Finset.erase_insert hb] using hev
  unfold degree at *
  omega

theorem singleton_half {F : Finset (Finset α)} {x : α}
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hx : {x} ∈ F) :
    F.card ≤ 2 * degree F x := by
  apply insertion_half
  intro A hA
  simpa using hc {x} hx A hA

theorem size_profile {F : Finset (Finset α)} {S : Finset α} (hne : S.Nonempty) :
    F.card + (S.card - 1) * (covers F S).card ≤
      (∑ A ∈ F, (S ∩ A).card) + (avoids F S).card := by
  unfold covers avoids
  rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones F, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ => ?_
  by_cases h : S ⊆ A
  · rw [ite_eq_left h, Finset.inter_eq_left.mpr h, mul_one]
    have := Finset.card_pos.mpr hne
    omega
  rw [ite_eq_right h, mul_zero]
  by_cases hd : Disjoint S A
  · rw [ite_eq_left hd]; omega
  rw [ite_eq_right hd]
  have hi : (S ∩ A).Nonempty := by
    rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨x,hx,hx'⟩ := hd
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
  have := Finset.card_pos.mpr hi
  omega

theorem trace_bound {F : Finset (Finset α)} {S : Finset α} (hsize : 2 ≤ S.card)
    (hu : ∀ A ∈ F, A ∪ S ∈ F) :
    ∃ x ∈ S, F.card + (S.card - 2) * (covers F S).card ≤ S.card * degree F x := by
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,hd⟩ := degree_witness (F := F) hn
  refine ⟨x,hx,le_trans ?_ hd⟩
  have h := size_profile (F := F) hn
  rw [show S.card - 1 = S.card - 2 + 1 by omega, add_mul, one_mul] at h
  have := avoid_injection hu
  omega

theorem two_set_half {F : Finset (Finset α)} {S : Finset α}
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hs : S ∈ F) (hsize : S.card = 2) :
    ∃ x ∈ S, F.card ≤ 2 * degree F x := by
  obtain ⟨x,hx,h⟩ := trace_bound hsize.ge (fun A hA => hc A hA S hs)
  exact ⟨x,hx,by simpa [hsize] using h⟩

def multiplicity (F : Finset (Finset α)) (S U : Finset α) : ℕ :=
  (F.filter fun A => A ∪ S = U).card

theorem mass_formula {F : Finset (Finset α)} {S : Finset α}
    (hu : ∀ A ∈ F, A ∪ S ∈ F) :
    ∑ U ∈ covers F S, multiplicity F S U = F.card := by
  simp only [multiplicity,Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones F]
  refine Finset.sum_congr rfl fun A hA => ?_
  have h : A ∪ S ∈ covers F S := Finset.mem_filter.mpr ⟨hu A hA,Finset.subset_union_right⟩
  simp [Finset.sum_ite_eq, h]

theorem bounded_multiplicity {F : Finset (Finset α)} {S : Finset α} {d : ℕ}
    (hu : ∀ A ∈ F, A ∪ S ∈ F) (hcap : ∀ U ∈ covers F S, multiplicity F S U ≤ d) :
    F.card ≤ d * (covers F S).card := by
  rw [← mass_formula hu, mul_comm]
  exact Finset.sum_le_card_nsmul (covers F S) (multiplicity F S) d hcap

theorem multiplicity_half {F : Finset (Finset α)} {S : Finset α}
    (hu : ∀ A ∈ F, A ∪ S ∈ F)
    (hcap : ∀ U ∈ covers F S, multiplicity F S U ≤ 2) :
    ∀ x ∈ S, F.card ≤ 2 * degree F x := by
  intro x hx
  refine (bounded_multiplicity hu hcap).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro A ha
  obtain ⟨hA,hsA⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hA,hsA hx⟩

theorem four_tenths {F : Finset (Finset α)} {S : Finset α}
    (hu : ∀ A ∈ F, A ∪ S ∈ F) (hk : 2 ≤ S.card)
    (hc : 2 * S.card * F.card < 5 * (F.card + (S.card - 2) * (covers F S).card)) :
    ∃ x ∈ S, 2 * F.card < 5 * degree F x := by
  obtain ⟨x,hx,h⟩ := trace_bound hk hu
  refine ⟨x,hx,?_⟩
  by_contra! hbad
  have hl := Nat.mul_le_mul_left S.card hbad
  nlinarith only [hc,hl,h]

theorem triple_five_twelfths {F : Finset (Finset α)} {S : Finset α}
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hs : S ∈ F) (hk : S.card = 3)
    (hm : ∀ U ∈ covers F S, multiplicity F S U ≤ 4) :
    ∃ x ∈ S, 5 * F.card ≤ 12 * degree F x := by
  have hu := fun A hA => hc A hA S hs
  have hbound := bounded_multiplicity hu hm
  obtain ⟨x,hx,h⟩ := trace_bound (by omega : 2 ≤ S.card) hu
  rw [hk] at h
  exact ⟨x,hx,by omega⟩

theorem density_half {F : Finset (Finset α)} {S : Finset α} (hne : S.Nonempty)
    (hd : F.card * S.card ≤ 2 * ∑ A ∈ F, (S ∩ A).card) :
    ∃ x ∈ S, F.card ≤ 2 * degree F x := by
  obtain ⟨x,hx,h⟩ := degree_witness (F := F) hne
  refine ⟨x,hx,?_⟩
  by_contra! hbad
  have hlt := Nat.mul_lt_mul_of_pos_left hbad (Finset.card_pos.mpr hne)
  nlinarith only [hd,h, hlt]

end FranklUnionClosedEntropy
