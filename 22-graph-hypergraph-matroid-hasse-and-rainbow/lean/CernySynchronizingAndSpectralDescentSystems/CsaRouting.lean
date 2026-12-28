import CernySynchronizingAndSpectralDescentSystems.CsaEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {Q I L : Type} [Fintype Q] [DecidableEq Q] [Fintype I]

structure Routes (A : DFA Q L) (I : Type) (D : ℕ) where
  word : I → List L
  short : ∀ i, (word i).length ≤ D
  idle : ∃ i, word i = []
  cover : ∀ x, Function.Bijective (fun i => act A (word i) x)

variable {A : DFA Q L} {D : ℕ}

theorem route_mean (R : Routes A I D) (u : List L) (S : Finset Q) (q : Q) :
    ∑ i, (pre A (u ++ R.word i) S).card = Fintype.card I * S.card := by
  have hc : Fintype.card I = Fintype.card Q := Fintype.card_congr
    (Equiv.ofBijective _ (R.cover q))
  have ht (x : Q) : (∑ i, if act A (R.word i) (act A u x) ∈ S then 1 else 0) = S.card := by
    refine Eq.trans (b := ∑ y : Q, if y ∈ S then 1 else 0) ?_ (by simp)
    exact Fintype.sum_equiv (Equiv.ofBijective _ (R.cover (act A u x))) _ _ (fun _ => rfl)
  simp only [pre, Finset.card_filter, act_append]
  rw [Finset.sum_comm]
  simp only [ht, Finset.sum_const, Finset.card_univ, smul_eq_mul, hc]

theorem route_rigid (R : Routes A I D) (u : List L) (S : Finset Q) (q : Q)
    (hn : ¬ExtendsIn A S (u.length + D)) (i : I) :
    (pre A (u ++ R.word i) S).card = S.card := by
  apply average_rigid _ _ (route_mean R u S q) _ i
  intro j
  apply Nat.le_of_not_lt
  intro hj
  exact hn ⟨_, by rw [List.length_append]; exact Nat.add_le_add_left (R.short j) _, hj⟩

theorem route_extension (R : Routes A I D) (h : IsSynchronizing A) (S : Finset Q)
    (hs : 0 < S.card) (hlt : S.card < Fintype.card Q) :
    ExtendsIn A S (Fintype.card Q - 1 + D) := by
  obtain ⟨q,_⟩ := Finset.card_pos.mp hs
  obtain ⟨w,hw,hne⟩ := short_change h S hs hlt
  obtain ⟨i,hi⟩ := R.idle
  by_contra hn
  apply hne
  have hh : ¬ExtendsIn A S (w.length + D) := by
    rintro ⟨u,hu,hg⟩
    exact hn ⟨u,by omega,hg⟩
  simpa only [hi,List.append_nil] using route_rigid R w S q hh i

def signBit (b : Bool) : ℤ := if b then -1 else 1

theorem sign_sum {X : Type} (e : X → Bool) (S : Finset X) :
    ∑ x ∈ S, signBit (e x) = (S.card : ℤ) - 2 * (S.filter (fun x => e x)).card := by
  have eq (x : X) : signBit (e x) = (1 : ℤ) - 2 * (if e x then 1 else 0) := by
    cases e x <;> decide
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem signed_correlation (R : Routes A I D) (e : Q → Bool) (t : I → Bool)
    (hr : ∀ i x, signBit (t i) = signBit (e x) * signBit (e (act A (R.word i) x)))
    (u : List L) (S : Finset Q) :
    ∑ i, signBit (t i) * ((pre A (u ++ R.word i) S).card : ℤ) =
      (∑ x, signBit (e (act A u x))) * ∑ y ∈ S, signBit (e y) := by
  have hw (i : I) : ((pre A (u ++ R.word i) S).card : ℤ) =
      ∑ x, if act A (R.word i) (act A u x) ∈ S then (1 : ℤ) else 0 := by
    simp only [pre, act_append, Finset.sum_boole]
  conv_lhs => simp only [hw, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have hs : (∑ y, if y ∈ S then signBit (e y) else 0) = ∑ y ∈ S, signBit (e y) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [← hs, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.ofBijective _ (R.cover (act A u x)))
  intro i
  rw [hr i (act A u x)]
  simp only [Equiv.ofBijective_apply, mul_ite, mul_one, mul_zero]

theorem signed_fast (R : Routes A I D) (e : Q → Bool) (t : I → Bool)
    (ht : ∑ i, signBit (t i) = 0)
    (hr : ∀ i x, signBit (t i) = signBit (e x) * signBit (e (act A (R.word i) x)))
    (b : L) (hb : ∑ x, signBit (e (A.step b x)) ≠ 0)
    (S : Finset Q) (ho : S.card % 2 = 1) : ExtendsIn A S (D+1) := by
  obtain ⟨q,_⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  by_contra hn
  have hno : ¬ExtendsIn A S ([b].length + D) := by simpa [Nat.add_comm] using hn
  have heq := signed_correlation R e t hr [b] S
  simp only [route_rigid R [b] S q hno, ← Finset.sum_mul, ht, zero_mul] at heq
  have ne : ∑ y ∈ S, signBit (e y) ≠ 0 := by rw [sign_sum]; omega
  exact mul_ne_zero hb ne heq.symm

theorem signed_bound (R : Routes A I D) (h : IsSynchronizing A)
    (hn : 2 ≤ Fintype.card Q) (hd : 2*D ≤ Fintype.card Q)
    (e : Q → Bool) (t : I → Bool) (ht : ∑ i, signBit (t i) = 0)
    (hr : ∀ i x, signBit (t i) = signBit (e x) * signBit (e (act A (R.word i) x)))
    (b : L) (hb : ∑ x, signBit (e (A.step b x)) ≠ 0) : CernyBound A := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ (R.cover (Classical.choice
    (Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)))))
  have even : Fintype.card Q % 2 = 0 := by
    rw [sign_sum, Finset.card_univ] at ht
    omega
  apply paired_bound h hn D 2 hd (by decide) (Nat.dvd_of_mod_eq_zero even)
  · exact fun S hs hlt => route_extension R h S (by omega) hlt
  · exact fun S _ _ ho => signed_fast R e t ht hr b hb S (by omega)

end CernySynchronizingAndSpectralDescentSystems
