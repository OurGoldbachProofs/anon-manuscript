module
public import SymmetricTableauxAndCodingBounds.TabCauchy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

/-- Vertical strips add at most one cell in each row. -/
def Vert (a c : Shape) : Prop := Valid a ∧ Valid c ∧ ∀ i, a i ≤ c i ∧ c i ≤ a i + 1

variable {a b c d : Shape} {t : ℕ}

lemma Valid.vert (ha : Valid a) : Vert a a :=
  ⟨ha,ha,fun _ => ⟨le_rfl,Nat.le_succ _⟩⟩

lemma Vert.zero (h : Vert a 0) : a = 0 :=
  funext fun i => Nat.eq_zero_of_le_zero (h.2.2 i).1

lemma Strip.validLeft (h : Strip a b) (hb : Valid b) : Valid a :=
  ⟨antitone_nat_of_succ_le fun i => (h (i+1)).1.trans (h i).2,
   ⟨height b, Nat.eq_zero_of_le_zero ((h _).1.trans_eq hb.height_zero)⟩⟩

/-- Dual insertion passes a bit through rows already forced to grow.
In a free row the incoming bit becomes the vertical increment, and
the old vertical increment becomes the outgoing bit. -/
noncomputable def carry (a b c : Shape) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | i+1 => if b i < c i then carry a b c t i else c i - a i

def dualBump (a b c : Shape) (t : ℕ) : Shape :=
  fun i => if b i < c i then c i else b i + carry a b c t i

lemma carry_le (hc : Vert a c) (ht : t ≤ 1) (b : Shape) (i : ℕ) :
    carry a b c t i ≤ 1 := by
  induction i with
  | zero => exact ht
  | succ i ih =>
    have := hc.2.2 i
    rw [carry]
    split <;> omega

theorem dualBump_strips (hb : Strip a b) (hc : Vert a c) (ht : t ≤ 1) :
    Vert b (dualBump a b c t) ∧ Strip c (dualBump a b c t) := by
  have hd : Strip c (dualBump a b c t) := by
    intro i
    have : c (i+1) ≤ c i := hc.2.1.1 (Nat.le_succ i)
    have := hb i
    have := hc.2.2 i
    have := carry_le hc ht b i
    unfold dualBump
    rw [carry]
    split_ifs <;> omega
  refine ⟨⟨hb.valid hc.1, hd.valid hc.2.1, ?_⟩,hd⟩
  intro i
  have := hb i
  have := hc.2.2 i
  have := carry_le hc ht b i
  unfold dualBump
  split <;> omega

lemma dualBump_sum (hb : Strip a b) (hc : Vert a c) (t k : ℕ) :
    (∑ i ∈ range k, dualBump a b c t i) + (∑ i ∈ range k, a i) + carry a b c t k =
    (∑ i ∈ range k, b i) + (∑ i ∈ range k, c i) + t := by
  induction k with
  | zero => simp [carry]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, carry]
    have := hb k
    have := hc.2.2 k
    unfold dualBump at *
    split_ifs <;> omega

theorem dualBump_size (hb : Strip a b) (hc : Vert a c) (ht : t ≤ 1) :
    size (dualBump a b c t) + size a = size b + size c + t := by
  obtain ⟨hd,he⟩ := dualBump_strips hb hc ht
  let k := height (dualBump a b c t)
  have dz : dualBump a b c t k = 0 := hd.2.1.height_zero
  have bz := Nat.eq_zero_of_le_zero ((hd.2.2 k).1.trans_eq dz)
  have cz := Nat.eq_zero_of_le_zero ((he k).1.trans_eq dz)
  have az := Nat.eq_zero_of_le_zero ((hb k).1.trans_eq bz)
  have hz : carry a b c t k = 0 := by simpa [dualBump,bz,cz] using dz
  rw [hd.2.1.size_eq dz, hc.1.size_eq az, hd.1.size_eq bz, hc.2.1.size_eq cz]
  simpa only [hz,add_zero] using dualBump_sum hb hc t k

/-- In reverse, read the bit from the next free row. -/
noncomputable def freeRow (b c : Shape) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, i ≤ j ∧ c j ≤ b j then Nat.find h else 0

noncomputable def readBit (b c d : Shape) (i : ℕ) :=
  d (freeRow b c i) - b (freeRow b c i)

noncomputable def dualUnbump (b c d : Shape) : Shape :=
  fun i => if b i < c i then b i else c i - readBit b c d (i+1)

lemma freeRow_spec (hc : Valid c) (b : Shape) (i : ℕ) :
    i ≤ freeRow b c i ∧ c (freeRow b c i) ≤ b (freeRow b c i) ∧
    ∀ j, i ≤ j → c j ≤ b j → freeRow b c i ≤ j := by
  have he : ∃ j, i ≤ j ∧ c j ≤ b j :=
    ⟨max i (height c), le_max_left _ _, by
      rw [hc.row_zero hc.height_zero (le_max_right i _)]
      exact Nat.zero_le _⟩
  unfold freeRow
  rw [dite_eq_left he]
  exact ⟨(Nat.find_spec he).1,(Nat.find_spec he).2,
    fun _ hi h => Nat.find_min' he ⟨hi,h⟩⟩

lemma readBit_free (hc : Valid c) {i : ℕ} (hi : c i ≤ b i) (d : Shape) :
    readBit b c d i = d i - b i := by
  have h := freeRow_spec hc b i
  rw [readBit, le_antisymm (h.2.2 _ le_rfl hi) h.1]

lemma readBit_pass (hc : Valid c) {i : ℕ} (hi : b i < c i) (d : Shape) :
    readBit b c d i = readBit b c d (i+1) := by
  have h := freeRow_spec hc b i
  have g := freeRow_spec hc b (i+1)
  have il : i+1 ≤ freeRow b c i := by
    have hn : i ≠ freeRow b c i := fun he => hi.not_ge (he.symm ▸ h.2.1)
    omega
  have eq := le_antisymm (h.2.2 _ (by omega) g.2.1) (g.2.2 _ il h.2.1)
  unfold readBit
  rw [eq]

lemma readBit_le (hb : Vert b d) (c : Shape) (i : ℕ) : readBit b c d i ≤ 1 := by
  unfold readBit
  have := hb.2.2 (freeRow b c i)
  omega

theorem dualUnbump_strips (hb : Vert b d) (hc : Strip c d) :
    Strip (dualUnbump b c d) b ∧ Vert (dualUnbump b c d) c := by
  have hv := hc.validLeft hb.2.1
  have hx (i : ℕ) : readBit b c d (i+1) ≤ c i - b (i+1) := by
    have := hc i
    have := hb.2.2 (i+1)
    by_cases he : c (i+1) ≤ b (i+1)
    · rw [readBit_free hv he]
      omega
    have := hc (i+1)
    have := readBit_le hb c (i+1)
    omega
  have hg : Strip (dualUnbump b c d) b := by
    intro i
    have := hx i
    have : b (i+1) ≤ b i := hb.1.1 (Nat.le_succ i)
    have := hb.2.2 (i+1)
    have := hc i
    unfold dualUnbump
    split <;> omega
  refine ⟨hg,hg.validLeft hb.1,hv,?_⟩
  intro i
  have := hb.2.2 i
  have := hc i
  have := readBit_le hb c (i+1)
  unfold dualUnbump
  split <;> omega

lemma readBit_bump (hc : Vert a c) (b : Shape) (t i : ℕ) :
    readBit b c (dualBump a b c t) i = carry a b c t i := by
  have h := freeRow_spec hc.2.1 b i
  have g (j : ℕ) (hij : i ≤ j) (hj : j ≤ freeRow b c i) :
      carry a b c t j = carry a b c t i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hl ih =>
      have he : b j < c j := by
        by_contra! hn
        have := h.2.2 j hl hn
        omega
      rw [carry, ite_eq_left he, ih (by omega)]
  unfold readBit dualBump
  rw [ite_eq_right (not_lt_of_ge h.2.1), Nat.add_sub_cancel_left, g _ h.1 le_rfl]

theorem dualUnbump_bump (hb : Strip a b) (hc : Vert a c) (t : ℕ) :
    dualUnbump b c (dualBump a b c t) = a := by
  funext i
  unfold dualUnbump
  rw [readBit_bump hc, carry]
  have := hb i
  have := hc.2.2 i
  split <;> omega

lemma carry_unbump (hb : Vert b d) (hc : Strip c d) (i : ℕ) :
    carry (dualUnbump b c d) b c (readBit b c d 0) i = readBit b c d i := by
  have hv := hc.validLeft hb.2.1
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [carry,ih]
    unfold dualUnbump
    split
    next h => exact readBit_pass hv h d
    next h =>
      by_cases he : c (i+1) ≤ b (i+1)
      · rw [readBit_free hv he]
        have := hc i
        omega
      have := hc i
      have := hc (i+1)
      have := readBit_le hb c (i+1)
      omega

theorem dualBump_unbump (hb : Vert b d) (hc : Strip c d) :
    dualBump (dualUnbump b c d) b c (readBit b c d 0) = d := by
  funext i
  unfold dualBump
  rw [carry_unbump hb hc]
  have := hb.2.2 i
  have := hc i
  split
  · omega
  · next h =>
    rw [readBit_free (hc.validLeft hb.2.1) (le_of_not_gt h)]
    omega

end SymmetricTableauxAndCodingBounds.Tableau
