module
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Growth
open Finset
open scoped Pointwise

variable {G : Type*} [DecidableEq G]

def fiber (A : Finset G) (f : G × G → G) (s : G) :=
  (A ×ˢ A).filter fun p => f p = s

def popular (A : Finset G) (f : G × G → G) (L n : ℕ) :=
  ((A ×ˢ A).image f).filter fun s => n ≤ L * #(fiber A f s)

theorem popular_bound {A : Finset G} {f : G × G → G} {L n C : ℕ}
    (hn : 0 < n) (ha : #A ≤ C * n) :
    #(popular A f L n) ≤ L * C ^ 2 * n := by
  let P := popular A f L n
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    #P * n = ∑ _ ∈ P, n := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ s ∈ P, L * #(fiber A f s) := sum_le_sum fun s hs => (mem_filter.mp hs).2
    _ = L * #{x ∈ A ×ˢ A | f x ∈ P} := by rw [← mul_sum, ← sum_card_fiberwise_eq_card_filter]; rfl
    _ ≤ L * #(A ×ˢ A) := Nat.mul_le_mul_left _ (card_filter_le ..)
    _ ≤ L * (C * n) ^ 2 := by rw [card_product, ← sq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
    _ = _ := by ring

section
variable [AddCommGroup G]

def nb (A P : Finset G) (x : G) := A.filter fun y => x + y ∈ P

theorem fiber_sum (A P : Finset G) :
    (∑ s ∈ P, #(fiber A (fun p => p.1 + p.2) s)) = ∑ y ∈ A, #(nb A P y) := by
  unfold fiber nb
  rw [sum_card_fiberwise_eq_card_filter, card_filter, sum_product]
  simp_rw [← card_filter]

theorem fiber_card (A : Finset G) (s : G) :
    #(fiber A (fun p => p.1 + p.2) s) ≤ #A := by
  refine card_le_card_of_injOn Prod.fst (fun _ h => (mem_product.mp (mem_filter.mp h).1).1) ?_
  intro x hx y hy h
  have he : x.1 + x.2 = y.1 + y.2 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [h] at he
  exact Prod.ext h (add_left_cancel he)

theorem popular_dense {A : Finset G} (hn : A.Nonempty) {K : ℕ}
    (he : #A ^ 3 ≤ K * A.addEnergy A) :
    ∃ P : Finset G, #P ≤ 2 * K * #A ∧ #A ^ 2 ≤ (2 * K) * ∑ y ∈ A, #(nb A P y) := by
  let t := fun s => #(fiber A (fun p => p.1 + p.2) s)
  let L := 2 * K
  let P := (A + A).filter fun s => #A ≤ L * t s
  have ht : (∑ s ∈ A + A, t s) = #A ^ 2 := by
    unfold t fiber
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_product, sq]
    exact fun _ hx => add_mem_add (mem_product.mp hx).1 (mem_product.mp hx).2
  have hp : #P ≤ L * #A := by
    apply Nat.le_of_mul_le_mul_right _ hn.card_pos
    calc
      #P * #A = ∑ _ ∈ P, #A := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ s ∈ P, L * t s := sum_le_sum fun _ hs => (mem_filter.mp hs).2
      _ ≤ L * (∑ s ∈ A + A, t s) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset ..))
      _ = _ := by rw [ht]; ring
  refine ⟨P, hp, ?_⟩
  have hb : ∀ s, L * t s ^ 2 ≤ #A * t s + if #A ≤ L * t s then L * #A * t s else 0 := by
    intro s
    rw [sq]
    by_cases h : #A ≤ L * t s
    · rw [ite_eq_left h, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (fiber_card A s))).trans
        (Nat.le_add_left ..)
    · rw [ite_eq_right h, add_zero, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (not_le.mp h).le
  have hu : L * A.addEnergy A ≤ #A ^ 3 + L * #A * ∑ y ∈ A, #(nb A P y) := by
    rw [addEnergy_eq_sum_sq', ← fiber_sum]
    calc
      _ ≤ ∑ s ∈ A + A, (#A * t s + if #A ≤ L * t s then L * #A * t s else 0) := by
        rw [mul_sum]; exact sum_le_sum fun s _ => hb s
      _ = #A * #A ^ 2 + L * #A * ∑ s ∈ P, t s := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum, ht, ← mul_sum]
      _ = _ := by change _ = #A ^ 3 + L * #A * ∑ s ∈ P, t s; ring
  apply Nat.le_of_mul_le_mul_left _ hn.card_pos
  rw [show #A * #A ^ 2 = #A ^ 3 by ring, ← mul_assoc, Nat.mul_comm #A (2 * K)]
  unfold L at hu
  rw [mul_assoc 2 K (A.addEnergy A)] at hu
  omega

def badRow (A P : Finset G) (q : ℕ) (U : Finset G) (x : G) :=
  #{z ∈ U | q * #(nb A P x ∩ nb A P z) < #A}

def badCount (A P : Finset G) (q : ℕ) (U : Finset G) :=
  ∑ x ∈ U, badRow A P q U x

theorem bad_count_sum (A P : Finset G) (q : ℕ) :
    q * (∑ y ∈ A, badCount A P q (nb A P y)) ≤ #A ^ 3 := by
  let b := fun x z => q * #(nb A P x ∩ nb A P z) < #A
  have hid : ∀ y, badCount A P q (nb A P y) =
      ∑ x ∈ A, ∑ z ∈ A, if b x z ∧ x + y ∈ P ∧ z + y ∈ P then 1 else 0 := by
    intro y
    unfold badCount badRow
    rw [nb, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter, sum_filter, add_comm y x]
    by_cases hxy : x + y ∈ P
    · rw [ite_eq_left hxy]
      refine sum_congr rfl fun z _ => ?_
      rw [add_comm y z]
      unfold b
      split_ifs <;> grind
    · simp [hxy]
  simp_rw [hid]
  rw [sum_comm, mul_sum]
  have hb : ∀ x, ∀ z, q * (∑ y ∈ A, if b x z ∧ x + y ∈ P ∧ z + y ∈ P then 1 else 0) ≤ #A := by
    intro x z
    by_cases h : b x z
    · simp only [h, true_and, ← card_filter]
      have he : A.filter (fun y => x + y ∈ P ∧ z + y ∈ P) = nb A P x ∩ nb A P z := by
        ext y
        simp only [nb, mem_inter, mem_filter]
        tauto
      rw [he]
      exact h.le
    · simp [h]
  calc
    _ ≤ ∑ _ ∈ A, ∑ _ ∈ A, #A := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun z _ => hb x z
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id]; ring

theorem large_nb {A P : Finset G} {L : ℕ} (hn : A.Nonempty) (hl : 0 < L)
    (hd : #A ^ 2 ≤ L * ∑ y ∈ A, #(nb A P y)) :
    ∃ U ⊆ A, #A ≤ 2 * L * #U ∧ 8 * badCount A P (16 * L ^ 2) U ≤ #U ^ 2 := by
  let q := 16 * L ^ 2
  have hc : #A ^ 3 ≤ L ^ 2 * ∑ y ∈ A, #(nb A P y) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hn.card_pos
    have hc : (∑ y ∈ A, #(nb A P y)) ^ 2 ≤ #A * ∑ y ∈ A, #(nb A P y) ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) A 1 (fun y => #(nb A P y))
    calc
      _ = (#A ^ 2) ^ 2 := by ring
      _ ≤ (L * ∑ y ∈ A, #(nb A P y)) ^ 2 := Nat.pow_le_pow_left hd 2
      _ ≤ _ := by rw [mul_pow, mul_left_comm #A]; exact Nat.mul_le_mul_left _ hc
  have hex : (∑ y ∈ A, (#A ^ 2 + q * badCount A P q (nb A P y))) ≤
      ∑ y ∈ A, 2 * L ^ 2 * #(nb A P y) ^ 2 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, ← mul_sum, mul_assoc 2]
    rw [show #A * #A ^ 2 = #A ^ 3 by ring]
    have := bad_count_sum A P q
    omega
  obtain ⟨y, hy, hh⟩ := exists_le_of_sum_le hn hex
  refine ⟨nb A P y, filter_subset .., ?_, ?_⟩
  · rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0), mul_pow, mul_pow, mul_assoc]
    have h0 := Nat.le_trans (Nat.le_add_right ..) hh
    rw [mul_assoc] at h0
    omega
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 * L ^ 2)
    rw [← mul_assoc, show 2 * L ^ 2 * 8 = q by unfold q; ring]
    exact (Nat.le_add_left ..).trans hh

theorem prune {A P U : Finset G} {q : ℕ} (hu : U.Nonempty)
    (hb : 8 * badCount A P q U ≤ #U ^ 2) :
    ∃ D ⊆ U, #U ≤ 2 * #D ∧ ∀ x ∈ D, ∀ y ∈ D,
      #U ≤ 2 * #{z ∈ U | #A ≤ q * #(nb A P x ∩ nb A P z) ∧ #A ≤ q * #(nb A P y ∩ nb A P z)} := by
  let D := U.filter fun x => 4 * badRow A P q U x ≤ #U
  refine ⟨D, filter_subset .., ?_, ?_⟩
  · have hu' : #(U \ D) * #U ≤ 4 * badCount A P q U := by
      calc
        _ = ∑ _ ∈ U \ D, #U := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
        _ ≤ ∑ x ∈ U \ D, 4 * badRow A P q U x := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hx, hd⟩ := mem_sdiff.mp hx
          exact le_of_not_ge fun h => hd (mem_filter.mpr ⟨hx, h⟩)
        _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
    have hd : 2 * #(U \ D) ≤ #U := by
      apply Nat.le_of_mul_le_mul_right _ hu.card_pos
      rw [mul_assoc]
      rw [sq] at hb
      omega
    have he : #U ≤ #(U \ D) + #D := card_le_card_sdiff_add_card
    omega
  · intro x hx y hy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    let B := fun w => U.filter fun z => q * #(nb A P w ∩ nb A P z) < #A
    change 4 * #(B x) ≤ #U at hx'
    change 4 * #(B y) ≤ #U at hy'
    have he : U \ (B x ∪ B y) =
        U.filter (fun z => #A ≤ q * #(nb A P x ∩ nb A P z) ∧ #A ≤ q * #(nb A P y ∩ nb A P z)) := by
      ext z
      simp only [B, mem_sdiff, mem_union, mem_filter, not_or]
      grind
    rw [← he]
    have h1 := card_union_le (B x) (B y)
    have h2 : #U ≤ #(U \ (B x ∪ B y)) + #(B x ∪ B y) := card_le_card_sdiff_add_card
    omega

end

theorem in_popular {A : Finset G} {f : G × G → G} {L n : ℕ} {s : G}
    (hn : 0 < n) (h : n ≤ L * #(fiber A f s)) :
    s ∈ popular A f L n := by
  have he : 0 < #(fiber A f s) := Nat.pos_of_ne_zero fun hh => by rw [hh, mul_zero] at h; omega
  obtain ⟨z, hz⟩ := card_pos.mp he
  exact mem_filter.mpr ⟨mem_image.mpr ⟨z, mem_filter.mp hz⟩, h⟩

def dif {G : Type*} [Sub G] (p : G × G) := p.1 - p.2

variable [AddCommGroup G]

theorem popular_common {A P : Finset G} {q : ℕ} {x z : G} (h : A.Nonempty)
    (hc : #A ≤ q * #(nb A P x ∩ nb A P z)) :
    x - z ∈ popular P dif q #A := by
  apply in_popular h.card_pos
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun y => (x + y, z + y))
  · intro y hy
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mk_mem_product (mem_filter.mp h₁).2 (mem_filter.mp h₂).2,
      add_sub_add_right_eq_sub ..⟩
  · exact fun a _ b _ he => add_left_cancel (congrArg Prod.fst he)

theorem many_differences {A P D U : Finset G} {q L : ℕ} (h : A.Nonempty)
    (hu : #A ≤ 2 * L * #U)
    (hc : ∀ x ∈ D, ∀ y ∈ D, #U ≤ 2 *
      #{z ∈ U | #A ≤ q * #(nb A P x ∩ nb A P z) ∧ #A ≤ q * #(nb A P y ∩ nb A P z)}) :
    D - D ⊆ popular (popular P dif q #A) dif (4 * L) #A := by
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
  apply in_popular h.card_pos
  apply hu.trans
  apply (Nat.mul_le_mul_left _ (hc x hx y hy)).trans
  rw [← mul_assoc, show 2 * L * 2 = 4 * L by ring]
  refine Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun z => (x - z, y - z)) ?_ ?_)
  · intro z hz
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mk_mem_product (popular_common h h₁) (popular_common h h₂),
      sub_sub_sub_cancel_right ..⟩
  · exact fun z _ t _ he => sub_right_injective (b := x) (congrArg Prod.fst he)

theorem dense_differences {A P : Finset G} {L : ℕ} (hn : A.Nonempty) (hl : 0 < L)
    (hp : #P ≤ L * #A) (hd : #A ^ 2 ≤ L * ∑ y ∈ A, #(nb A P y)) :
    ∃ D ⊆ A, #A ≤ 4 * L * #D ∧ #(D - D) ≤ 1024 * L ^ 9 * #A := by
  obtain ⟨U, hua, hu, hb⟩ := large_nb hn hl hd
  have hne : U.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, card_empty, mul_zero] at hu
    exact hn.card_pos.not_ge hu
  obtain ⟨D, hd, hs, hc⟩ := prune hne hb
  refine ⟨D, hd.trans hua, hu.trans ((Nat.mul_le_mul_left _ hs).trans ?_), ?_⟩
  · exact (by ring : 2 * L * (2 * #D) = 4 * L * #D).le
  · apply (card_le_card (many_differences hn hu hc)).trans
    refine (popular_bound hn.card_pos (popular_bound hn.card_pos hp)).trans ?_
    exact (by ring : _ = 1024 * L ^ 9 * #A).le

theorem small_sum {D : Finset G} {N : ℕ} (hd : D.Nonempty) (h : #(D - D) ≤ N * #D) :
    #(D + D) ≤ N ^ 2 * #D := by
  have he := pluennecke_ruzsa_inequality_nsmul_sub hd D 2
  have hq : ((D - D).card : ℚ≥0) / #D ≤ N :=
    (div_le_iff₀ (by positivity : (0 : ℚ≥0) < #D)).mpr (by exact_mod_cast h)
  rw [succ_nsmul, one_nsmul] at he
  have hu := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2)
    (by positivity))
  exact_mod_cast hu

/-- Symmetric Balog–Szemerédi–Gowers with explicit integer losses. -/
theorem bsg (A : Finset G) {K : ℕ} (hk : 0 < K) (he : #A ^ 3 ≤ K * A.addEnergy A) :
    ∃ D ⊆ A, #A ≤ 8 * K * #D ∧ #(D + D) ≤ 2 ^ 44 * K ^ 20 * #A := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, by simp⟩
  obtain ⟨P, hp, hd⟩ := popular_dense hn he
  obtain ⟨D, hd, hs, hc⟩ := dense_differences hn (by positivity) hp hd
  rw [show 4 * (2 * K) = 8 * K by ring] at hs
  have hne : D.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, card_empty, mul_zero] at hs
    exact hn.card_pos.not_ge hs
  have hdiff : #(D - D) ≤ (2 ^ 22 * K ^ 10) * #D := by
    refine hc.trans ((Nat.mul_le_mul_left _ hs).trans ?_)
    exact (by ring : _ = (2 ^ 22 * K ^ 10) * #D).le
  refine ⟨D, hd, hs, (small_sum hne hdiff).trans ?_⟩
  rw [mul_pow, ← pow_mul, ← pow_mul]
  exact Nat.mul_le_mul_left _ (card_le_card hd)

end BooleanFourierAndSunflowers.Growth
