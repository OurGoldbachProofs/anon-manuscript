module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

/-- Rows are indexed from zero, with trailing zero rows. -/
abbrev Shape := ℕ → ℕ

def Valid (a : Shape) : Prop := Antitone a ∧ ∃ t, a t = 0

def Strip (a b : Shape) : Prop := ∀ i, a i ≤ b i ∧ b (i+1) ≤ a i

noncomputable def height (a : Shape) : ℕ := by
  classical
  exact if h : ∃ i, a i = 0 then Nat.find h else 0

noncomputable def size (a : Shape) := ∑ i ∈ range (height a), a i

variable {a b c d : Shape}

lemma valid_zero : Valid 0 := ⟨antitone_const, ⟨0, rfl⟩⟩

lemma Valid.strip (ha : Valid a) : Strip a a :=
  fun i => ⟨le_rfl, ha.1 (Nat.le_succ i)⟩

lemma Valid.height_zero (ha : Valid a) : a (height a) = 0 := by
  unfold height
  rw [dite_eq_left ha.2]
  exact Nat.find_spec ha.2

lemma Valid.row_zero (ha : Valid a) {i j : ℕ} (hi : a i = 0) (hij : i ≤ j) :
    a j = 0 := Nat.eq_zero_of_le_zero ((ha.1 hij).trans_eq hi)

lemma Strip.valid (h : Strip a b) (ha : Valid a) : Valid b :=
  ⟨antitone_nat_of_succ_le fun i => (h i).2.trans (h i).1,
   ⟨height a + 1, Nat.eq_zero_of_le_zero ((h _).2.trans_eq ha.height_zero)⟩⟩

lemma Strip.zero (h : Strip a 0) : a = 0 :=
  funext fun i => Nat.eq_zero_of_le_zero (h i).1

lemma Valid.size_eq (ha : Valid a) {t : ℕ} (ht : a t = 0) :
    size a = ∑ i ∈ range t, a i := by
  unfold size
  apply sum_subset
  · apply range_mono
    unfold height
    rw [dite_eq_left ha.2]
    exact Nat.find_min' ha.2 ht
  · intro i _ hi
    exact ha.row_zero ha.height_zero (by simpa using hi)

@[simp] theorem size_zero : size 0 = 0 := by
  simp [size]

lemma Strip.size_le (h : Strip a b) (ha : Valid a) : size a ≤ size b := by
  have hb := h.valid ha
  rw [ha.size_eq (t := height b) (Nat.eq_zero_of_le_zero
       ((h _).1.trans_eq hb.height_zero))]
  exact sum_le_sum fun i _ => (h i).1

lemma Valid.row_le (ha : Valid a) (i : ℕ) : a i ≤ size a := by
  by_cases hi : i < height a
  · exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  · rw [ha.row_zero ha.height_zero (by omega : height a ≤ i)]
    exact Nat.zero_le _

lemma Valid.height_le_size (ha : Valid a) : height a ≤ size a := by
  have h1 : ∀ i ∈ range (height a), 1 ≤ a i := by
    intro i hi
    by_contra! h
    have ht : height a ≤ i := by
      unfold height
      rw [dite_eq_left ha.2]
      exact Nat.find_min' ha.2 (by omega)
    exact (mem_range.mp hi).not_ge ht
  simpa [size] using sum_le_sum h1

/-- At one box of the growth diagram, the old common corner is a, its
neighbors b and c. New letters enter row zero. Overlap of the two
horizontal strips is bumped into the next row. -/
def bump (a b c : Shape) (t : ℕ) : Shape
  | 0 => max (b 0) (c 0) + t
  | i+1 => max (b (i+1)) (c (i+1)) + (min (b i) (c i) - a i)

/-- Undo the overlap in each row from the carry one row lower. -/
def unbump (b c d : Shape) : Shape :=
  fun i => min (b i) (c i) - (d (i+1) - max (b (i+1)) (c (i+1)))

def ejected (b c d : Shape) : ℕ := d 0 - max (b 0) (c 0)

lemma bump_symm (a b c : Shape) (t : ℕ) : bump a b c t = bump a c b t := by
  funext i
  cases i <;> simp [bump, max_comm, min_comm]

lemma bump_strips (hb : Strip a b) (hc : Strip a c) (t : ℕ) :
    Strip b (bump a b c t) ∧ Strip c (bump a b c t) := by
  have ub (i : ℕ) : bump a b c t (i+1) ≤ min (b i) (c i) := by
    rw [bump]
    have := hb i
    have := hc i
    omega
  have lb (i : ℕ) : max (b i) (c i) ≤ bump a b c t i := by
    cases i <;> simp [bump]
  constructor <;> intro i <;> specialize ub i <;> specialize lb i <;> omega

lemma unbump_strips (hb : Strip b d) (hc : Strip c d) :
    Strip (unbump b c d) b ∧ Strip (unbump b c d) c := by
  constructor <;> intro i <;> unfold unbump <;>
    have _ := hb i <;> have _ := hc i <;> have _ := hb (i+1) <;>
    have _ := hc (i+1) <;> omega

theorem unbump_bump (hb : Strip a b) (hc : Strip a c) (t : ℕ) :
    unbump b c (bump a b c t) = a := by
  funext i
  simp only [unbump, bump]
  have := hb i
  have := hc i
  omega

@[simp] theorem ejected_bump (a b c : Shape) (t : ℕ) :
    ejected b c (bump a b c t) = t := by simp [ejected, bump]

theorem bump_unbump (hb : Strip b d) (hc : Strip c d) :
    bump (unbump b c d) b c (ejected b c d) = d := by
  funext i
  have := hb i
  have := hc i
  cases i with
  | zero => simp only [bump, ejected]; omega
  | succ i =>
    have := hb i
    have := hc i
    simp only [bump, unbump]
    omega

/-- The unconsumed bump is the boundary correction in a finite sum. -/
lemma bump_sum (hb : Strip a b) (hc : Strip a c) (t k : ℕ) :
    (∑ i ∈ range k, bump a b c t i) + (∑ i ∈ range k, a i) +
      bump a b c t k =
    (∑ i ∈ range k, b i) + (∑ i ∈ range k, c i) + t + max (b k) (c k) := by
  induction k with
  | zero => simp [bump, add_comm]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, bump]
    have := hb k
    have := hc k
    omega

theorem bump_size (ha : Valid a) (hb : Strip a b) (hc : Strip a c) (t : ℕ) :
    size (bump a b c t) + size a = size b + size c + t := by
  obtain ⟨hd, he⟩ := bump_strips hb hc t
  have hv := hd.valid (hb.valid ha)
  let k := height (bump a b c t)
  have hz : bump a b c t k = 0 := hv.height_zero
  have bz : b k = 0 := Nat.eq_zero_of_le_zero ((hd k).1.trans_eq hz)
  have cz : c k = 0 := Nat.eq_zero_of_le_zero ((he k).1.trans_eq hz)
  have az : a k = 0 := Nat.eq_zero_of_le_zero ((hb k).1.trans_eq bz)
  rw [hv.size_eq hz, ha.size_eq az, (hb.valid ha).size_eq bz, (hc.valid ha).size_eq cz]
  simpa only [hz, bz, cz, max_self, add_zero] using bump_sum hb hc t k

end SymmetricTableauxAndCodingBounds.Tableau
