import Char2Symplectic.DirectedCoeff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Matrix Finset
variable {K : Type} [Field K] [Fintype K] [CharP K 2]

def weight (q : ℕ) (x : K) := ∑ i ∈ Ico 1 q, (x⁻¹)^i

theorem expMoment {i d : ℕ} (hk : 4 < Fintype.card K)
    (hi : 0 < i) (h : i < Fintype.card K - 1) (hd : d < Fintype.card K - 1) :
    ∑ x : K, (x⁻¹)^i * x^d = if i = d then 1 else 0 := by
  rcases lt_trichotomy i d with hij | rfl | hji
  · have he (x : K) : (x⁻¹)^i * x^d = x^(d-i) := by
      by_cases hx : x = 0
      · simp [hx, zero_pow (by omega : d-i ≠ 0), zero_pow hi.ne']
      · conv_lhs => rhs; rw [← Nat.add_sub_of_le hij.le, pow_add]
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_mul]
    simp only [he, ite_eq_right hij.ne]
    exact FiniteField.sum_pow_lt_card_sub_one K _ (by omega)
  · have he (x : K) : (x⁻¹)^i * x^i = x⁻¹*x := by
      by_cases hx : x = 0
      · simp [hx, zero_pow hi.ne']
      · rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
    simp only [he, ite_true, divSum hk]
  · have he (x : K) : (x⁻¹)^i * x^d = (x⁻¹)^(i-d) := by
      by_cases hx : x = 0
      · simp [hx, zero_pow (by omega : i-d ≠ 0), zero_pow hi.ne']
      · conv_lhs => lhs; rw [← Nat.sub_add_cancel hji.le, pow_add]
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]
    simp only [he, ite_eq_right hji.ne']
    rw [show (∑ x : K, (x⁻¹)^(i-d)) = ∑ x : K, x^(i-d) from
      Equiv.sum_comp (Equiv.inv K) (fun x => x^(i-d))]
    exact FiniteField.sum_pow_lt_card_sub_one K _ (by omega)

theorem moment {q d : ℕ} (hk : q*q + q + 5 < Fintype.card K)
    (hd : d ≤ q*q + q) :
    ∑ x : K, weight q x * x^d = if d ∈ Ico 1 q then 1 else 0 := by
  simp only [weight, sum_mul]
  rw [sum_comm, ← sum_ite_eq (Ico 1 q) d (fun _ => (1 : K))]
  apply sum_congr rfl
  intro i hi
  simp only [show (d = i) ↔ (i = d) from eq_comm]
  have := mem_Ico.mp hi
  exact expMoment (by omega) this.1 (by omega) (by omega)

variable {β : Type} [DecidableEq β]

theorem affineMoment {q m : ℕ} (hk : q*q + q + 5 < Fintype.card K)
    (s : Finset β) (hs : s.card ≤ q) (hm : m ≤ q*q)
    (a b : β → K) :
    ∑ x : K, weight q x * (x^m * ∏ j ∈ s, (x*b j + a j)) =
      ∑ u ∈ s.powerset, (if m + u.card ∈ Ico 1 q then (1 : K) else 0) *
        ((∏ j ∈ u, b j) * ∏ j ∈ s \ u, a j) := by
  simp only [prod_add (fun j => _ * b j) a, prod_mul_distrib, prod_const, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro u hu
  have he := card_le_card (mem_powerset.mp hu)
  rw [← moment hk (show m + u.card ≤ q*q + q by omega), sum_mul]
  apply sum_congr rfl
  intro x _
  rw [pow_add]
  ring

theorem noTail {q m : ℕ} (hk : q*q + q + 5 < Fintype.card K)
    (s : Finset β) (hs : s.card ≤ q) (hm : m ≤ q*q) (h : q ≤ m)
    (a b : β → K) :
    ∑ x : K, weight q x * (x^m * ∏ j ∈ s, (x*b j + a j)) = 0 := by
  rw [affineMoment hk s hs hm]
  apply sum_eq_zero
  intro u _
  simp [mem_Ico, show ¬m + u.card < q by omega]

variable [Fintype β]

theorem endMoment {q : ℕ} (hk : q*q + q + 5 < Fintype.card K)
    (h : Fintype.card β = q) (hq : 0 < q) (a b : β → K) :
    ∑ x : K, weight q x * (∏ j, (x*b j + a j)) =
      (∏ j, (b j + a j)) + (∏ j, a j) + (∏ j, b j) := by
  have he := affineMoment hk univ (by simpa using h.le) (Nat.zero_le _) a b
  simp only [pow_zero, one_mul, zero_add] at he
  rw [he, prod_add b a]
  let v (u : Finset β) := (∏ j ∈ u, b j) * ∏ j ∈ univ \ u, a j
  have ha : ∏ j, a j = ∑ u ∈ (univ : Finset β).powerset, if u = ∅ then v u else 0 := by
    simp [v]
  have hb : ∏ j, b j = ∑ u ∈ (univ : Finset β).powerset, if u = univ then v u else 0 := by
    simp [v]
  rw [ha, hb, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro u _
  change (if u.card ∈ Ico 1 q then (1 : K) else 0) * v u =
      v u + (if u = ∅ then v u else 0) + (if u = univ then v u else 0)
  have hn : (univ : Finset β) ≠ ∅ := by
    rw [← nonempty_iff_ne_empty, ← card_pos, card_univ, h]
    exact hq
  by_cases hz : u = ∅
  · simp [hz, hn.symm, CharTwo.add_self_eq_zero]
  by_cases hu : u = univ
  · simp [hu, hn, h, CharTwo.add_self_eq_zero]
  have hpos : 1 ≤ u.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ u,hu⟩)
  rw [card_univ, h] at hlt
  simp [hz,hu,mem_Ico,hpos,hlt]

theorem localMoment {q : ℕ} (hk : q*q + q + 5 < Fintype.card K)
    (h : Fintype.card β = q) (hq : 0 < q) (a b c : β → K) :
    ∑ x : K, weight q x * (∏ j, (x^q*c j + (x*b j + a j))) =
      (∏ j, (b j + a j)) + (∏ j, a j) + (∏ j, b j) := by
  simp only [prod_add (fun j => _ ^ q * c j), prod_mul_distrib, prod_const, mul_sum]
  rw [sum_comm, sum_eq_single ∅]
  · simpa using endMoment hk h hq a b
  · intro s _ hs
    have hle := s.card_le_univ.trans h.le
    have hm := noTail hk (univ \ s) ((univ \ s).card_le_univ.trans h.le)
      (Nat.mul_le_mul_left q hle)
      (Nat.le_mul_of_pos_right q (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))) a b
    rw [← zero_mul (∏ j ∈ s, c j), ← hm, sum_mul]
    refine sum_congr rfl ?_
    intro x _
    rw [pow_mul]
    ring
  · simp

end Char2Symplectic.Network
