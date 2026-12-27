import GaloisEmbeddingAndMassey.WangReciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Wang

variable {m p : ℕ} [Fact p.Prime]

/-- Add an unramified character with a specified value at the uniformizer. -/
noncomputable def adjust (χ : LocalChar ℚ_[p] m) (b : ZMod m) : LocalChar ℚ_[p] m where
  value x := χ.value x + x.valuation * b
  mul x y hx hy := by
    rw [χ.mul x y hx hy, Padic.valuation_mul hx hy, Int.cast_add, add_mul]
    abel

noncomputable def unitsOnly (χ : LocalChar ℚ_[p] m) : LocalChar ℚ_[p] m :=
  adjust χ (-χ.value p)

theorem normalized (χ : LocalChar ℚ_[p] m) :
    (unitsOnly χ).value p = 0 := by simp [unitsOnly, adjust]

theorem restored (χ : LocalChar ℚ_[p] m) :
    adjust (unitsOnly χ) (χ.value p) = χ := by
  cases χ with
  | mk f h =>
    simp [unitsOnly, adjust, mul_neg, add_assoc]

variable {ι : Type*} [Fintype ι] {P : ι → ℕ} [hp : ∀ i, Fact (P i).Prime]
  {q : ℕ} [Fact q.Prime]

/-- Restrict the finitely many normalized local characters to the diagonal. -/
noncomputable def diagonal (χ : ∀ i, LocalChar ℚ_[P i] m)
    (η : LocalChar ℚ_[q] m) : LocalChar ℚ m where
  value x := (∑ i, (unitsOnly (χ i)).value x) + η.value x
  mul x y hx hy := by
    have hd (i : ι) := (unitsOnly (χ i)).mul x y (Rat.cast_ne_zero.mpr hx)
      (Rat.cast_ne_zero.mpr hy)
    have he := η.mul x y (Rat.cast_ne_zero.mpr hx) (Rat.cast_ne_zero.mpr hy)
    simp only [Rat.cast_mul, hd, he, Finset.sum_add_distrib]
    abel

/-- The unique choice at all finite uniformizers, including primes
away from the proposed conductor. -/
def uniformizer (α : LocalChar ℚ m) (r : ℕ) := -α.value r

def infinityPart (α : LocalChar ℚ m) (x : ℚ) : ZMod m :=
  if x < 0 then -α.value (-1) else 0

def finitePart (α : LocalChar ℚ m) (x : ℚ) : ZMod m :=
  α.value x + (x.num.natAbs.primeFactorsList.map (uniformizer α)).sum -
    (x.den.primeFactorsList.map (uniformizer α)).sum

theorem factors (α : LocalChar ℚ m) (l : List ℕ) (hl : l.prod ≠ 0) :
    (l.map (uniformizer α)).sum = -α.value l.prod := by
  induction l with
  | nil =>
    have h := char_power α (one_ne_zero : (1 : ℚ) ≠ 0) 0
    simp at h
    simp [h]
  | cons x xs ih =>
    rw [List.prod_cons, mul_ne_zero_iff] at hl
    rw [List.map_cons, List.sum_cons, List.prod_cons, ih hl.2, Nat.cast_mul,
      α.mul _ _ (Nat.cast_ne_zero.mpr hl.1) (Nat.cast_ne_zero.mpr hl.2), uniformizer, neg_add]

theorem factors_nat (α : LocalChar ℚ m) (n : ℕ) (hn : n ≠ 0) :
    (n.primeFactorsList.map (uniformizer α)).sum = -α.value n := by
  have h := Nat.prod_primeFactorsList hn
  rw [factors _ _ (by rwa [h]), h]

theorem sign_order (α : LocalChar ℚ m) : infinityPart α (-1) + infinityPart α (-1) = 0 := by
  have h := α.mul (-1) (-1) (by norm_num) (by norm_num)
  have e := char_power α (one_ne_zero : (1 : ℚ) ≠ 0) 0
  norm_num at e
  norm_num [e] at h
  simp only [infinityPart, neg_lt_zero.mpr (one_pos : (0 : ℚ) < 1), ite_true, ← neg_add,
    ← h, neg_zero]

theorem principal_balance (α : LocalChar ℚ m) (x : ℚ) (hx : x ≠ 0) :
    finitePart α x + infinityPart α x = 0 := by
  have hd := x.den_ne_zero
  have hn := Rat.num_ne_zero.mpr hx
  have ha : x.num.natAbs ≠ 0 := by omega
  have he := α.mul x x.den hx (Nat.cast_ne_zero.mpr hd)
  have eq := (div_eq_iff (Nat.cast_ne_zero.mpr hd : (x.den : ℚ) ≠ 0)).mp x.num_div_den
  rw [← eq] at he
  rw [finitePart, factors_nat α _ ha, factors_nat α _ hd, infinityPart]
  split
  · next h =>
    have hn' : x.num < 0 := Rat.num_neg.mpr h
    have hm := α.mul (-1) x.num.natAbs (by norm_num) (Nat.cast_ne_zero.mpr ha)
    rw [show (-1 : ℚ) * x.num.natAbs = x.num by
      rw [neg_one_mul]; exact_mod_cast (by omega : -(x.num.natAbs : ℤ) = x.num)] at hm
    rw [he] at hm
    calc
      _ = α.value x + α.value x.den - (α.value (-1) + α.value x.num.natAbs) := by abel
      _ = 0 := sub_eq_zero.mpr hm
  · next h =>
    have hn' : 0 ≤ x.num := le_of_not_gt (fun h' => h (Rat.num_neg.mp h'))
    have hc : (x.num.natAbs : ℚ) = x.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn']
    rw [hc, he]
    abel

/-- The row equations force equality of all the original local characters,
including their full ramified parts. -/
theorem patch (χ : ∀ i, LocalChar ℚ_[P i] m) (η : LocalChar ℚ_[q] m)
    (h : ∀ i, (χ i).value (P i) + (∑ j, (unitsOnly (χ j)).value (P i)) +
        η.value (P i) = 0) :
    (∀ i, adjust (unitsOnly (χ i)) (uniformizer (diagonal χ η) (P i)) = χ i) ∧
    (∀ x : ℚ, x ≠ 0 → finitePart (diagonal χ η) x + infinityPart (diagonal χ η) x = 0) := by
  refine ⟨?_, principal_balance _⟩
  intro i
  have hu : uniformizer (diagonal χ η) (P i) = (χ i).value (P i) := by
    simp only [uniformizer, diagonal, Rat.cast_natCast]
    exact (eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h i)).symm
  rw [hu, restored]

end GaloisEmbeddingAndMassey.Wang

