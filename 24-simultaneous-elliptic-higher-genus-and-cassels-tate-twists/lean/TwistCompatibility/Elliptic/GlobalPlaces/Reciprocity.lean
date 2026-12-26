import TwistCompatibility.Elliptic.GlobalPlaces.Symbols

noncomputable section
namespace TwistCompatibility.Elliptic.GlobalPlaces

local notation "F" => ZMod 2

variable {S : Finset ℕ} {a b : ℤ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem odd_symm (i : ℕ) (a b : ℤ) : atOdd i a b = atOdd i b a := by
  unfold atOdd
  split
  · simp only [Odd.symbol]
    ring
  rfl

theorem away_two (hp : p ≠ 2) : ((2 : ℤ) : ZMod p) ≠ 0 := by
  simpa using (ZMod.prime_ne_zero p 2 hp)

def Small (a : ℤ) : Prop := a = -1 ∨ a = 2

theorem Small.unit (ha : Small a) (hp : p ≠ 2) : (a : ZMod p) ≠ 0 := by
  rcases ha with rfl|rfl
  · simp
  exact away_two hp

private theorem small_small (S : Finset ℕ) (ha : Small a) (hb : Small b) : total S a b = 0 := by
  have h (i : ℕ) (_ : i ∈ S) : atOdd i a b = 0 := by
    by_cases t : i.Prime ∧ i ≠ 2
    · let : Fact i.Prime := ⟨t.1⟩
      exact odd_unit_zero (ha.unit t.2) (hb.unit t.2)
    rw [atOdd,dite_eq_right t]
  rw [total,Finset.sum_eq_zero h,add_zero]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [signBit,atTwo,DyadicPadic.mn,cl_two,DyadicPadic.hilbert2,CharTwo.add_self_eq_zero]

private theorem prime_small (hp : p ≠ 2) (hs : p ∈ S) (ha : Small a) : total S p a = 0 := by
  have h (i : ℕ) (_ : i ∈ S) (hi : i ≠ p) : atOdd i p a = 0 := by
    by_cases t : i.Prime ∧ i ≠ 2
    · let : Fact i.Prime := ⟨t.1⟩
      exact odd_unit_zero (by simpa using ZMod.prime_ne_zero i p hi) (ha.unit t.2)
    rw [atOdd,dite_eq_right t]
  rw [total,Finset.sum_eq_single_of_mem _ hs h,prime_unit hp (ha.unit hp)]
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp
  rcases ha with rfl|rfl <;>
    simp [not_lt_of_ge (Int.natCast_nonneg p),signBit,atTwo,cl_odd hp,DyadicPadic.mn,cl_two,Redei.symbol_minus ho,
      Redei.symbol_two ho,DyadicPadic.hilbert2,CharTwo.add_self_eq_zero,← add_assoc]

private theorem same_prime (hp : p ≠ 2) (hs : p ∈ S) : total S p p = 0 := by
  have h (i : ℕ) (_ : i ∈ S) (hi : i ≠ p) : atOdd i p p = 0 := by
    by_cases t : i.Prime
    · let : Fact i.Prime := ⟨t⟩
      have ht : ((p:ℤ) : ZMod i) ≠ 0 := by simpa using ZMod.prime_ne_zero i p hi
      exact odd_unit_zero ht ht
    simp [atOdd,t]
  rw [total,Finset.sum_eq_single_of_mem _ hs h,prime_self hp,two_odd hp hp]
  have he : ∀ x : F, x*x = x := by decide
  simp [not_lt_of_ge (Int.natCast_nonneg p),signBit,he,CharTwo.add_self_eq_zero]

theorem prime_prime (hp : p ≠ 2) (hq : q ≠ 2) (hs : p ∈ S) (ht : q ∈ S) :
    total S p q = 0 := by
  by_cases he : p = q
  · subst q
    exact same_prime hp hs
  have h (i : ℕ) (_ : i ∈ S) (hi : i ∉ ({p,q} : Finset ℕ)) : atOdd i p q = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    by_cases t : i.Prime
    · let : Fact i.Prime := ⟨t⟩
      exact odd_unit_zero (by simpa using ZMod.prime_ne_zero i p hi.1)
        (by simpa using ZMod.prime_ne_zero i q hi.2)
    simp [atOdd,t]
  have hsub : ({p,q} : Finset ℕ) ⊆ S := by simp [Finset.subset_iff,hs,ht]
  rw [total,← Finset.sum_subset hsub h,Finset.sum_pair he,two_odd hp hq,
    prime_unit hp (by simpa using ZMod.prime_ne_zero p q he),odd_symm q,
    prime_unit hq (by simpa using ZMod.prime_ne_zero q p (Ne.symm he)),
    ← Redei.star_reciprocity hp hq,Redei.star_symbol hq hp (Ne.symm he)]
  simp [not_lt_of_ge (Int.natCast_nonneg p),signBit]
  exact (by decide : ∀ x y : F, x + (y+x+y) = 0) _ _

def Atom (S : Finset ℕ) (a : ℤ) : Prop :=
  Small a ∨ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∈ S ∧ a = p

theorem atom_pair (ha : Atom S a) (hb : Atom S b) : total S a b = 0 := by
  rcases ha with ha|⟨p,hp,hn,hs,rfl⟩ <;> rcases hb with hb|⟨q,hq,hm,ht,rfl⟩
  · exact small_small S ha hb
  · let : Fact q.Prime := ⟨hq⟩
    rw [total_symm]
    exact prime_small hm ht ha
  · let : Fact p.Prime := ⟨hp⟩
    exact prime_small hn hs hb
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact prime_prime hn hm hs ht

/-- Every odd prime divisor is included. Extra primes and nonprime indices
contribute zero when both entries are units. -/
def Covers (S : Finset ℕ) (a : ℤ) : Prop :=
  ∀ p, p.Prime → p ≠ 2 → p ∣ a.natAbs → p ∈ S

theorem by_atoms (P : ℤ → Prop) (one : P 1) (atom : ∀ x, Atom S x → P x)
    (mul : ∀ x y, x ≠ 0 → y ≠ 0 → P x → P y → P (x*y))
    (ha : a ≠ 0) (hs : Covers S a) : P a := by
  have h : ∀ l : List ℕ, (∀ x ∈ l, x ∈ a.natAbs.primeFactorsList) →
      (l.prod : ℤ) ≠ 0 ∧ P l.prod := by
    intro l
    induction l with
    | nil => simpa using one
    | cons x l ih =>
      intro ht
      obtain ⟨hn,hl⟩ := ih (fun y hy => ht y (List.mem_cons_of_mem _ hy))
      have hm := ht x List.mem_cons_self
      have hp := Nat.prime_of_mem_primeFactorsList hm
      have hx : (x : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      rw [List.prod_cons,Nat.cast_mul]
      refine ⟨mul_ne_zero hx hn,mul _ _ hx hn (atom x ?_) hl⟩
      by_cases e : x = 2
      · exact Or.inl (Or.inr (by simp [e]))
      exact Or.inr ⟨x,hp,e,hs x hp e (Nat.dvd_of_mem_primeFactorsList hm),rfl⟩
  have ht := h a.natAbs.primeFactorsList (fun _ hx => hx)
  rw [Nat.prod_primeFactorsList (by omega)] at ht
  rcases Int.natAbs_eq a with e|e
  · exact e.symm ▸ ht.2
  have hw := mul (-1) _ (by decide) ht.1 (atom _ (Or.inl (Or.inl rfl))) ht.2
  rwa [neg_one_mul,← e] at hw

theorem sum_atoms (hs : Covers S a) (ha : a ≠ 0) (hb : ∀ x, Atom S x → total S x b = 0) :
    total S a b = 0 := by
  apply by_atoms (fun x => total S x b = 0) _ hb _ ha hs
  · have h := total_mul S (one_ne_zero : (1:ℤ) ≠ 0) one_ne_zero b
    rwa [one_mul,CharTwo.add_self_eq_zero] at h
  intro x y hx hy h k
  rw [total_mul S hx hy,h,k,zero_add]

theorem reciprocity (ha : a ≠ 0) (hb : b ≠ 0) (hs : Covers S a) (ht : Covers S b) :
    total S a b = 0 := by
  apply sum_atoms hs ha
  intro x hx
  rw [total_symm]
  exact sum_atoms ht hb (fun _ hy => atom_pair hy hx)

def symbolSign (u : F) : ℤ := (-1)^u.val

theorem sign_add (x y : F) : symbolSign (x+y) = symbolSign x * symbolSign y := by
  revert x y
  decide

theorem sign_sum (S : Finset ℕ) (f : ℕ → F) :
    symbolSign (∑ i ∈ S, f i) = ∏ i ∈ S, symbolSign (f i) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,sign_add,ih]

theorem product_formula (ha : a ≠ 0) (hb : b ≠ 0) (hs : Covers S a) (ht : Covers S b) :
    symbolSign (signBit a * signBit b) * symbolSign (atTwo a b) *
      ∏ p ∈ S, symbolSign (atOdd p a b) = 1 := by
  rw [← sign_sum,← sign_add,← sign_add]
  exact congrArg symbolSign (reciprocity ha hb hs ht)

theorem tuple_reciprocity {n : ℕ} (x y : Fin n → ℤ)
    (hx : ∀ i, x i ≠ 0 ∧ Covers S (x i)) (hy : ∀ i, y i ≠ 0 ∧ Covers S (y i)) :
    (∑ i, signBit (x i) * signBit (y i)) + (∑ i, atTwo (x i) (y i)) +
      ∑ p ∈ S, ∑ i, atOdd p (x i) (y i) = 0 := by
  rw [Finset.sum_comm (s := S),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun i _ => reciprocity (hx i).1 (hy i).1 (hx i).2 (hy i).2)

end TwistCompatibility.Elliptic.GlobalPlaces
