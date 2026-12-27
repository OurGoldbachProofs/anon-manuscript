module
public import CubicTwistsAndSumOfTwoCubes.CtcSigns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open Finset

lemma inert_seeds (W : DedekindWindow) (d : ℕ) :
    ∃ S : Finset ℕ, S.card = d ∧ ∀ p ∈ S, Nat.Prime p ∧ p%9=8 := by
  induction d with
  | zero => exact ⟨∅, by simp⟩
  | succ d ih =>
    obtain ⟨S,hs,hp⟩ := ih
    obtain ⟨q,hq,hb,_,he⟩ := W.inert (S.sup id)
    have hn : q ∉ S := fun h => hb.not_ge (le_sup (f := id) h)
    refine ⟨insert q S, by rw [card_insert_of_notMem hn,hs], ?_⟩
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hq,he⟩
    · exact hp p h

lemma support_primes {S T : Finset ℕ} (h : Compatible S T) :
    ∀ p ∈ S ∪ T, Nat.Prime p := by
  intro p hp
  rcases mem_union.mp hp with e|e
  · exact (h.2.1 _ e).1
  · exact (h.2.2 _ e).1

lemma pad_seeds (W : DedekindWindow) {S : Finset ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p ∧ p%9=8) (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧ Compatible S T := by
  induction k with
  | zero => exact ⟨∅,by simp [Compatible]; exact hp⟩
  | succ k ih =>
    obtain ⟨T,ht,h⟩ := ih
    obtain ⟨q,hq,hl,_,he,hc⟩ := W.supply (S ∪ T) ((S ∪ T).sup id) (support_primes h)
    have hn : q ∉ S ∪ T := fun m => hl.not_ge (le_sup (f := id) m)
    simp only [mem_union,not_or] at hn
    refine ⟨insert q T, by rw [card_insert_of_notMem hn.2,ht],
      disjoint_insert_right.mpr ⟨hn.1,h.1⟩,hp,?_⟩
    intro l hm
    rcases mem_insert.mp hm with rfl|hm
    · refine ⟨hq,he,fun p hpm hne => (hc _ ?_).1⟩
      simpa [hne] using hpm
    obtain ⟨hl',he',hu⟩ := h.2.2 l hm
    refine ⟨hl',he',fun p hpm hne => ?_⟩
    by_cases e : p = q
    · subst p
      exact (hc l (mem_union_right _ hm)).2
    · exact hu p (by simpa [e] using hpm) hne

lemma mod_product (S : Finset ℕ) (a : ℕ) (h : ∀ p ∈ S, p%9=a) :
    (∏ p ∈ S, p) % 9 = a^S.card % 9 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, card_insert_of_notMem hp, pow_succ', Nat.mul_mod,
      h p (mem_insert_self _ _), ih (fun q e => h q (mem_insert_of_mem e))]
    rw [Nat.mul_mod_mod]

lemma product_residue {S T : Finset ℕ} {q : ℕ} (h : Compatible S T)
    (hq : Admissible S T q) : param S T q % 9 = 8^S.card * 2 % 9 := by
  have hs := mod_product S 8 (fun p hp => (h.2.1 p hp).2)
  have ht := mod_product T 1 (fun p hp => (h.2.2 p hp).2.1)
  simp only [one_pow, Nat.reduceMod] at ht
  rw [param, Nat.mul_mod, Nat.mul_mod _ (∏ p ∈ T, p), hs, ht, mul_one,
    Nat.mod_mod, hq.2.1, Nat.mod_mul_mod]

lemma powers_eight (d : ℕ) : 8^d * 2 % 9 = 2 ∨ 8^d * 2 % 9 = 7 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ',mul_assoc,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

lemma product_data {S T : Finset ℕ} {q : ℕ} (h : Compatible S T)
    (hq : Admissible S T q) :
    Squarefree (param S T q) ∧ (param S T q).primeFactors = insert q (S ∪ T) ∧
    q ≤ param S T q := by
  have hs : ∀ p ∈ insert q (S ∪ T), Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|m
    · exact hq.1
    exact support_primes h p m
  have e : param S T q = ∏ p ∈ insert q (S ∪ T), p := by
    rw [param,prod_insert hq.2.2.1,prod_union h.1,mul_comm]
  have hf : (param S T q).primeFactors = insert q (S ∪ T) := by rw [e,Nat.primeFactors_prod hs]
  have sf := Nat.squarefree_prod_primeFactors (param S T q)
  rw [hf,← e] at sf
  have hmem : q ∈ (param S T q).primeFactors := by rw [hf]; simp
  exact ⟨sf,hf,Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) (Nat.mem_primeFactors.mp hmem).2.1⟩

lemma product_sign {S T : Finset ℕ} {q : ℕ} (h : Compatible S T)
    (hq : Admissible S T q) : sign (param S T q) = (-1 : ℤ)^S.card := by
  have he : localThree (param S T q) = 1 := by
    rw [localThree, product_residue h hq]
    rcases powers_eight S.card with h'|h' <;> rw [h'] <;> decide
  have hs : ∏ p ∈ S, localAway p = (-1 : ℤ)^S.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    have := (h.2.1 p hp).2
    rw [localAway, ite_eq_left (by omega)]
  have ht : ∏ p ∈ T, localAway p = 1 := by
    apply prod_eq_one
    intro p hp
    have := (h.2.2 p hp).2.1
    rw [localAway,ite_eq_right (by omega)]
  have := hq.2.1
  rw [sign,he,(product_data h hq).2.1,prod_insert hq.2.2.1,prod_union h.1,hs,ht,
    localAway,ite_eq_left (by omega)]
  ring

end CubicTwistsAndSumOfTwoCubes
