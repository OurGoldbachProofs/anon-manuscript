import GeneralSkolemPositivity.Arithmetic
import GeneralSkolemPositivity.Blocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

open Finset Polynomial

variable {I : Type*} {K : Type} [Field K]

def term (P : I → K[X]) (α : I → K) (n : ℕ) (i : I) : K :=
  (P i).eval (n : K) * α i ^ n

/-- Height data on a single merged class. The rational bounds on radical
and coefficient growth may be rounded up separately. -/
structure TailData (P : I → K[X]) (α : I → K) (H : UniformHeight I K) where
  δ : ℚ
  radSlope : ℚ
  radCost : ℚ
  coeffSlope : ℚ
  coeffCost : ℚ
  pos : 0 < δ
  s1 : 0 ≤ radSlope + coeffSlope
  s0 : 0 ≤ radCost + coeffCost
  contact : ∀ n t, (∀ i ∈ t, term P α n i ≠ 0) →
    H.A * (H.disc + H.radical t (term P α n)) + H.B ≤
      radSlope * Real.log (n + 2) + radCost
  ratio : ∀ n t, 1 < t.card → (∀ i ∈ t, term P α n i ≠ 0) →
    (δ : ℝ) * n ≤ H.height t (term P α n) +
      coeffSlope * Real.log (n + 2) + coeffCost

variable {P : I → K[X]} {α : I → K} {H : UniformHeight I K}

def tailLimit (D : TailData P α H) : ℕ :=
  nodeLimit D.δ (D.radSlope + D.coeffSlope) (D.radCost + D.coeffCost)

theorem active_bound (D : TailData P α H) (s : Finset I) {n : ℕ}
    (hz : ∑ i ∈ s, term P α n i = 0) (live : ∃ i ∈ s, term P α n i ≠ 0) :
    n < tailLimit D := by
  classical
  let u := s.filter fun i => term P α n i ≠ 0
  have hu : u.Nonempty := by
    obtain ⟨i, hi, h⟩ := live
    exact ⟨i, mem_filter.mpr ⟨hi,h⟩⟩
  have hu0 : ∑ i ∈ u, term P α n i = 0 :=
    (sum_filter_of_ne (fun _ _ h => h)).trans hz
  obtain ⟨t, ht, hm⟩ := extract_block hu hu0
  have hne : ∀ i ∈ t, term P α n i ≠ 0 := fun i hi => (mem_filter.mp (ht hi)).2
  have hcard : 1 < t.card := by
    have hc := hm.1.card_pos
    by_contra! hb
    obtain ⟨a, ha⟩ := card_eq_one.mp (show t.card = 1 by omega)
    exact hne a (ha.symm ▸ mem_singleton_self a) (by simpa [ha] using hm.2.1)
  apply stop_node D.pos D.s1 D.s0
  push_cast
  linarith only [D.ratio n t hcard hne, H.estimate t _ hm hne, D.contact n t hne]

theorem tail_zeros (D : TailData P α H) (s : Finset I) (n : ℕ) :
    (∑ i ∈ s, term P α n i) = 0 ↔
    (n < tailLimit D ∧ (∑ i ∈ s, term P α n i) = 0) ∨
    (∀ i ∈ s, term P α n i = 0) := by
  constructor
  · intro h
    by_cases common : ∀ i ∈ s, term P α n i = 0
    · exact Or.inr common
    push Not at common
    exact Or.inl ⟨active_bound D s h common, h⟩
  · exact fun h => h.elim And.right sum_eq_zero

theorem finite_tail [CharZero K] (D : TailData P α H) (s : Finset I)
    (live : ∃ i ∈ s, P i ≠ 0 ∧ α i ≠ 0) :
    {n | (∑ i ∈ s, term P α n i) = 0}.Finite := by
  obtain ⟨i, hi, hp, ha⟩ := live
  have hroot := (Polynomial.finite_setOfPred_isRoot hp).preimage
    (Nat.cast_injective (R := K)).injOn
  apply ((Set.finite_lt_nat (tailLimit D)).union hroot).subset
  intro n hn
  rcases (tail_zeros D s n).mp hn with h | h
  · exact Or.inl h.1
  · exact Or.inr ((mul_eq_zero.mp (h i hi)).resolve_right (pow_ne_zero _ ha))

/-- Split input after the zero-root transient. Empty supports give whole classes. -/
structure SplitTail (u : ℕ → K) (k L : ℕ) (I : Type*) (H : UniformHeight I K) where
  support : Fin L → Finset I
  poly : Fin L → I → K[X]
  base : Fin L → I → K
  merged : ∀ r n, u (k + r.val + L * n) = ∑ i ∈ support r, term (poly r) (base r) n i
  kept : ∀ r i, i ∈ support r → poly r i ≠ 0 ∧ base r i ≠ 0
  bounds : ∀ r, TailData (poly r) (base r) H

theorem effective_sml [CharZero K] {u : ℕ → K} {k L : ℕ} (hL : 0 < L)
    (T : SplitTail u k L I H) :
    ∃ E : Finset ℕ, ∃ A : Finset (Fin L), ∀ j, u j = 0 ↔
      j ∈ E ∨ ∃ r ∈ A, ∃ n : ℕ, j = k + r.val + L * n := by
  classical
  let A := univ.filter (fun r => T.support r = ∅)
  let E := {j | u j = 0 ∧ ¬ ∃ r ∈ A, ∃ n : ℕ, j = k + r.val + L * n}
  let S := fun r : Fin L => {n | (T.support r).Nonempty ∧ u (k + r.val + L * n) = 0}
  have hS : ∀ r, (S r).Finite := by
    intro r
    rcases (T.support r).eq_empty_or_nonempty with he | hn
    · simp [S, he]
    obtain ⟨i, hi⟩ := hn
    apply (finite_tail (T.bounds r) (T.support r) ⟨i, hi, T.kept r i hi⟩).subset
    intro n h
    exact (T.merged r n).symm.trans h.2
  have hE : E.Finite := by
    apply ((Set.finite_lt_nat k).union (Set.finite_iUnion (fun r =>
      (hS r).image (fun n => k + r.val + L * n)))).subset
    rintro j ⟨hz, hno⟩
    by_cases hj : j < k
    · exact Or.inl hj
    let r : Fin L := ⟨(j - k) % L, Nat.mod_lt _ hL⟩
    let n := (j - k) / L
    have he : k + r.val + L * n = j := by
      rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (le_of_not_gt hj)]
    refine Or.inr (Set.mem_iUnion.mpr ⟨r, n, ⟨?_, he.symm ▸ hz⟩, he⟩)
    exact nonempty_iff_ne_empty.mpr fun e =>
      hno ⟨r, mem_filter.mpr ⟨mem_univ r, e⟩, n, he.symm⟩
  refine ⟨hE.toFinset, A, fun j => ?_⟩
  rw [hE.mem_toFinset]
  constructor
  · intro hz
    exact or_iff_not_imp_right.mpr fun hn => ⟨hz, hn⟩
  · rintro (h | ⟨r, hr, n, rfl⟩)
    · exact h.1
    · rw [T.merged, (mem_filter.mp hr).2, sum_empty]

#print axioms active_bound
#print axioms tail_zeros
#print axioms finite_tail
#print axioms effective_sml

end GeneralSkolemPositivity
