import GaloisEmbeddingAndMassey.MasseyIntervals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Massey

open Unitriangular Cohomology Finset

variable {n : ℕ} {G R : Type*} [TopologicalSpace G] [CommRing R]
variable {s : Finset (Idx n)} {l r a b i j k : Idx n}

/-- Contract the open interval (i,j) to a single step. -/
def cut (s : Finset (Idx n)) (i j : Idx n) := s.filter (fun k => k ≤ i ∨ j ≤ k)

def fixedPart (i j a b : Idx n) : Prop := b ≤ i ∨ j ≤ a ∨ (a = i ∧ b = j)

def seed (A : Array1 G R n) (i j : Idx n) (t : C1 G R) : Array1 G R n :=
  fun a b => if a = i ∧ b = j then t else A a b

def splice (A D : Array1 G R n) (i j : Idx n) : Array1 G R n :=
  fun a b => if a ≤ i ∧ j ≤ b then A a b + D a b else A a b

theorem cut_gap (s : Finset (Idx n)) (i j a b : Idx n) :
    gap (cut s i j) a b = (gap s a b).filter (fun k => k ≤ i ∨ j ≤ k) := by
  ext k
  simp only [gap,cut,mem_filter]
  tauto

theorem cut_same (h : b ≤ i ∨ j ≤ a) : gap (cut s i j) a b = gap s a b := by
  rw [cut_gap]
  apply filter_true_of_mem
  intro k hk
  obtain ⟨_,ak,kb⟩ := inside hk
  exact h.imp (fun t => kb.le.trans t) (fun t => t.trans ak.le)

theorem cut_smaller (c : cell s l r i j) (h : gap s i j ≠ ∅) :
    (gap (cut s i j) l r).card < (gap s l r).card := by
  rw [cut_gap]
  apply card_lt_card
  rw [ssubset_iff_of_subset (filter_subset _ _)]
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨_,ik,kj⟩ := inside hk
  exact ⟨k,c.gap_le hk,fun e => ((mem_filter.mp e).2).elim ik.not_ge kj.not_ge⟩

theorem splice_value (A D : Array1 G R n) (ij : i < j) (c : cell s l r a b)
    (agree : ∀ p q, cell (cut s i j) l r p q → fixedPart i j p q →
      D p q = seed A i j (D i j) p q) :
    value s (splice A D i j) a b = value s A a b +
      (if a ≤ i ∧ j ≤ b then value (cut s i j) D a b else 0) := by
  by_cases cross : a ≤ i ∧ j ≤ b
  · rw [ite_eq_left cross]
    unfold value
    rw [cut_gap,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    obtain ⟨ks,ak,kb⟩ := inside hk
    obtain ⟨ca,cb⟩ := c.parts hk
    by_cases kl : k ≤ i
    · have cm : cell (cut s i j) l r a k :=
        ⟨mem_filter.mpr ⟨ca.1,.inl cross.1⟩,mem_filter.mpr ⟨ks,.inl kl⟩,ca.2.2⟩
      have e := agree a k cm (.inl kl)
      simp only [seed, ite_eq_right (by exact fun h => (kl.trans_lt ij).ne h.2 :
        ¬(a = i ∧ k = j))] at e
      rw [ite_eq_left (Or.inl kl),e]
      simp [splice,not_le.mpr (kl.trans_lt ij),kl,cross.2,cup_add_right]
    by_cases kr : j ≤ k
    · have cm : cell (cut s i j) l r k b :=
        ⟨mem_filter.mpr ⟨ks,.inr kr⟩,mem_filter.mpr ⟨cb.2.1,.inr cross.2⟩,cb.2.2⟩
      have e := agree k b cm (.inr (.inl kr))
      simp only [seed, ite_eq_right (by exact fun h => (ij.trans_le kr).ne' h.1 :
        ¬(k = i ∧ b = j))] at e
      rw [ite_eq_left (Or.inr kr),e]
      simp [splice,kl,kr,cross.1,cup_add_left]
    simp [splice,kl,kr]
  · rw [ite_eq_right cross,add_zero]
    apply sum_congr rfl
    intro k hk
    obtain ⟨_,ak,kb⟩ := inside hk
    have h1 : ¬(a ≤ i ∧ j ≤ k) := fun e => cross ⟨e.1,e.2.trans kb.le⟩
    have h2 : ¬(k ≤ i ∧ j ≤ b) := fun e => cross ⟨ak.le.trans e.1,e.2⟩
    simp only [splice,ite_eq_right h1,ite_eq_right h2]

variable [Group G] [ContinuousMul G]

theorem seed_law {A : Array1 G R n} (ha : Proper s l r A) (c : cell s l r i j)
    {t : C1 G R} (ht : Closed t) (d : cell (cut s i j) l r a b) (p : fixedPart i j a b) :
    law (cut s i j) (seed A i j t) a b := by
  have ij := c.2.2.2.1
  have e : cell s l r a b :=
    ⟨(mem_filter.mp d.1).1,(mem_filter.mp d.2.1).1,d.2.2⟩
  by_cases pair : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := pair
    have empty : gap (cut s a b) a b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨ks,ak,kb⟩ := inside hk
      exact ((mem_filter.mp ks).2).elim ak.not_ge kb.not_ge
    simpa [law,value,empty,seed] using (show δ t = 0 from ht)
  have side : b ≤ i ∨ j ≤ a := p.imp_right (fun e => e.resolve_right pair)
  have pr : ¬(a = l ∧ b = r) := by
    obtain ⟨_,_,li,_,jr⟩ := c
    unfold Idx at *
    omega
  unfold law value
  rw [cut_same side,show seed A i j t a b = A a b from ite_eq_right pair,ha a b e pr]
  apply sum_congr rfl
  intro k hk
  obtain ⟨_,ak,kb⟩ := inside hk
  have h1 : ¬(a = i ∧ k = j) := by unfold Idx at *; omega
  have h2 : ¬(k = i ∧ b = j) := by unfold Idx at *; omega
  simp only [seed,ite_eq_right h1,ite_eq_right h2]

theorem one_change {m : ℕ} (ends : cell s l r l r) (zero : AllZero G R n m) (size : (gap s l r).card ≤ m)
    {A : Array1 G R n} (ha : Proper s l r A) (c : cell s l r i j) (h : gap s i j ≠ ∅)
    {t : C1 G R} (ht : Closed t) :
    ∃ B : Array1 G R n, Proper s l r B ∧
      (∀ a b, cell s l r a b → ¬(a ≤ i ∧ j ≤ b) → B a b = A a b) ∧
      B i j = A i j + t ∧ Exact (value s B l r - value s A l r) := by
  have ij := c.2.2.2.1
  have down : ∀ a b k, k ∈ gap (cut s i j) a b → fixedPart i j a b →
      fixedPart i j a k ∧ fixedPart i j k b := by
    intro a b k hk p
    obtain ⟨ks,ak,kb⟩ := inside hk
    have side := (mem_filter.mp ks).2
    unfold fixedPart at *
    unfold Idx at *
    omega
  obtain ⟨D,fit,full⟩ := extend zero ((cut_smaller c h).trans_le size) (fixedPart i j)
    down (seed A i j t) (fun _ _ d p => seed_law ha c ht d p)
  have e : D i j = t := by
    rw [fit i j ⟨mem_filter.mpr ⟨c.1,.inl le_rfl⟩,mem_filter.mpr ⟨c.2.1,.inr le_rfl⟩,
      c.2.2⟩ (.inr (.inr ⟨rfl,rfl⟩))]
    simp [seed]
  have matchD : ∀ p q, cell (cut s i j) l r p q → fixedPart i j p q →
      D p q = seed A i j (D i j) p q := by rw [e]; exact fit
  have crossCell (a b : Idx n) (d : cell s l r a b) (x : a ≤ i ∧ j ≤ b) :
      cell (cut s i j) l r a b :=
    ⟨mem_filter.mpr ⟨d.1,.inl x.1⟩,mem_filter.mpr ⟨d.2.1,.inr x.2⟩,d.2.2⟩
  refine ⟨splice A D i j,?_,fun a b _ x => ite_eq_right x,by simp [splice,e],?_⟩
  · intro a b d p
    unfold law
    change δ (if a ≤ i ∧ j ≤ b then A a b + D a b else A a b) = _
    rw [splice_value A D ij d matchD]
    split
    · rename_i x
      rw [map_add,ha a b d p,full a b (crossCell a b d x)]
    · rw [add_zero,ha a b d p]
  · have x : l ≤ i ∧ j ≤ r := ⟨c.2.2.1,c.2.2.2.2⟩
    rw [splice_value A D ij ends matchD,ite_eq_left x,add_sub_cancel_left]
    exact ⟨D l r,full l r (crossCell l r ends x)⟩

end Massey
end GaloisEmbeddingAndMassey
