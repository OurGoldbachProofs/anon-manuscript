module

public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ShortArcZeroDensity

/-- Compress the atom list without rounding. -/
theorem select_group {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (tot : ∑ i ∈ s, w i = 2) (bound : ∀ i ∈ s, w i ≤ 2/3) :
    ∃ t ⊆ s, 2/5 ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i ≤ 2/3 := by
  classical
  let good := s.powerset.filter fun t => ∑ i ∈ t, w i ≤ 2/3
  have mem (t : Finset ι) : t ∈ good ↔ t ⊆ s ∧ ∑ i ∈ t, w i ≤ 2/3 := by
    simp only [good, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨t, ht, hmax⟩ := good.exists_max_image (fun t => ∑ i ∈ t, w i)
    ⟨∅, (mem ∅).mpr ⟨Finset.empty_subset _, by simp; norm_num⟩⟩
  obtain ⟨ts, small⟩ := (mem t).mp ht
  refine ⟨t, ts, ?_, small⟩
  by_contra! h
  let u := s \ t
  have balance : (∑ i ∈ u, w i) + (∑ i ∈ t, w i) = 2 :=
    (Finset.sum_sdiff ts).trans tot
  have single (i) (hi : i ∈ u) : w i ≤ ∑ j ∈ t, w j := by
    have hs := (Finset.mem_sdiff.mp hi).1
    simpa only [Finset.sum_singleton] using hmax {i}
      ((mem _).mpr ⟨Finset.singleton_subset_iff.mpr hs, by simpa using bound i hs⟩)
  have many : 5 ≤ u.card := by
    by_contra! hc
    have h' : (u.card : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hc
    have hsum := Finset.sum_le_sum (s := u)
      (fun i hi => (single i hi).trans h.le)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  obtain ⟨i, hi, hm⟩ := u.exists_min_image w (Finset.card_pos.mp (by omega))
  have top : 2/3 < w i + ∑ j ∈ t, w j := by
    by_contra! hbad
    have ht' : insert i t ∈ good := (mem _).mpr
      ⟨Finset.insert_subset (Finset.mem_sdiff.mp hi).1 ts, by
        rwa [Finset.sum_insert (Finset.mem_sdiff.mp hi).2]⟩
    have h' := hmax _ ht'
    rw [Finset.sum_insert (Finset.mem_sdiff.mp hi).2] at h'
    linarith [pos i (Finset.mem_sdiff.mp hi).1]
  have pair (j) (hj : j ∈ u.erase i) : 2/3 - w i ≤ w j := by
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hj
    by_contra! hbad
    have hij : ({j,i} : Finset ι) ∈ good := (mem _).mpr
      ⟨Finset.insert_subset (Finset.mem_sdiff.mp hu).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hi).1),
        by rw [Finset.sum_insert (by simpa using hne : j ∉ ({i} : Finset ι)),
            Finset.sum_singleton]; linarith⟩
    have h' := hmax _ hij
    rw [Finset.sum_insert (by simpa using hne : j ∉ ({i} : Finset ι)),
        Finset.sum_singleton] at h'
    linarith [single i hi, hm j hu]
  have hc : (4 : ℝ) ≤ ((u.erase i).card : ℝ) := by
    rw [Finset.card_erase_of_mem hi]
    exact_mod_cast (show 4 ≤ u.card - 1 by omega)
  have large (a : ℝ) (ha : 0 ≤ a) (hl : ∀ j ∈ u.erase i, a ≤ w j) :
      4*a + w i ≤ ∑ j ∈ u, w j := by
    have hs := Finset.sum_le_sum hl
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    linarith [mul_le_mul_of_nonneg_right hc ha, u.sum_erase_add w hi]
  rcases le_total (1/3 : ℝ) (w i) with hi'|hi'
  · linarith [large (w i) (by linarith) (fun j hj => hm j (Finset.mem_erase.mp hj).2), single i hi]
  · linarith [large (2/3-w i) (by linarith) pair, single i hi]

/-- All variables are logarithmic exponents in Q. x = 2v. The multiplicity
bound is for one pair of occupied arcs, with one fine endpoint fixed. -/
def Collision (u x t d p : ℝ) : Prop :=
  let z := 2-p
  ∃ k : ℝ, 0 ≤ k ∧ d+3-x ≤ 2*z+k ∧
    (k ≤ 2*p-z+t ∨ ∃ r : ℝ,
      ((2*r = 2-z-k ∧
        4-u ≤ 2*z+k + max (2*r) (x+r+t/2-d) + (x+r+t/2-d)) ∨
       (r = 1+p-z-k ∧
        4-u ≤ 2*z+k + max (2*r+t) (x+r+t-d) + (x+r+t-d))))

theorem alternatives {u x t d p : ℝ} (hu : 0 ≤ u) (h : Collision u x t d p) :
    let F := u+x+t-d
    1-F ≤ p ∨ p+t ≤ 2*F ∨ 1+t ≤ 3*F := by
  unfold Collision at h
  dsimp only at h ⊢
  obtain ⟨k,hk,hcount,h3|⟨r,⟨hr,hc⟩|⟨hr,hc⟩⟩⟩ := h
  · left; linarith
  · right; left
    rcases le_total (2*r) (x+r+t/2-d) with h'|h'
    · rw [max_eq_right h'] at hc; linarith
    · rw [max_eq_left h'] at hc; linarith
  · right; right
    rcases le_total (2*r+t) (x+r+t-d) with h'|h'
    · rw [max_eq_right h'] at hc; linarith
    · rw [max_eq_left h'] at hc; linarith

theorem cluster {ι : Type*} {u x t d : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hd : d ≤ t) (s : Finset ι) (w : ι → ℝ) (tot : ∑ i ∈ s, w i = 2)
    (pos : ∀ i ∈ s, 0 < w i) (atom : ∀ i ∈ s, w i ≤ 1/2+x/2)
    (test : ∀ a ⊆ s, 2/5 ≤ ∑ i ∈ a, w i → ∑ i ∈ a, w i ≤ 2/3 →
      Collision u x t d (∑ i ∈ a, w i)) :
    min (1/3) (1/5+t/2) ≤ u+x+t-d := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨a,hs,lo,hi⟩ := select_group s w pos tot (fun i hi => by linarith [atom i hi])
  rcases alternatives hu (test a hs lo hi) with h'|h'|h' <;> linarith

theorem sparse_ceiling {u x t d : ℝ} (hu : 0 ≤ u) (hd : d ≤ x+t/2) :
    t/2 ≤ u+x+t-d := by linarith

theorem vertex_four : Collision 0 (1/4) 0 0 (1/2) := by
  refine ⟨0, by norm_num, by norm_num, Or.inr ⟨1/4, Or.inl ?_⟩⟩
  norm_num

theorem vertex_five (t : ℝ) (ht' : t ≤ 4/15) :
    Collision 0 (1/5+t/2) t t (2/5) := by
  refine ⟨0, by norm_num, by linarith, Or.inr ⟨1/5, Or.inl ⟨by norm_num, ?_⟩⟩⟩
  rw [max_eq_left (by linarith)]
  linarith

#print axioms select_group
#print axioms alternatives
#print axioms cluster
#print axioms sparse_ceiling
#print axioms vertex_four
#print axioms vertex_five

end ShortArcZeroDensity
