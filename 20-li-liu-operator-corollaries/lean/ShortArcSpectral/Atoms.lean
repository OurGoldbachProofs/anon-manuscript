module

public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace ShortArcSpectral

/-- A single selection lemma for all three possible cutoffs. The parameter
n is one less than the reciprocal of the desired lower cutoff. -/
theorem grouping {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (tot : ∑ i ∈ s, w i = 1)
    {n : ℕ} {l b : ℝ} (hl : (n+1 : ℝ)*l ≤ 1)
    (hb : 2 ≤ (n+2 : ℝ)*b) (sep : 3*l ≤ 2*b)
    (pl : 0 < l) (bound : ∀ i ∈ s, w i ≤ b) :
    ∃ t ⊆ s, l ≤ ∑ i ∈ t, w i ∧ ∑ i ∈ t, w i ≤ b := by
  classical
  let good := s.powerset.filter fun t => ∑ i ∈ t, w i ≤ b
  have mem (t : Finset ι) : t ∈ good ↔ t ⊆ s ∧ ∑ i ∈ t, w i ≤ b := by
    simp only [good, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨t, ht, hmax⟩ := good.exists_max_image (fun t => ∑ i ∈ t, w i)
    ⟨∅, (mem ∅).mpr ⟨Finset.empty_subset _, by rw [Finset.sum_empty]; linarith⟩⟩
  obtain ⟨ts, small⟩ := (mem t).mp ht
  refine ⟨t, ts, ?_, small⟩
  by_contra! h
  let u := s \ t
  have balance : (∑ i ∈ u, w i) + (∑ i ∈ t, w i) = 1 :=
    (Finset.sum_sdiff ts).trans tot
  have single (i) (hi : i ∈ u) : w i ≤ ∑ j ∈ t, w j := by
    have hs := (Finset.mem_sdiff.mp hi).1
    simpa only [Finset.sum_singleton] using hmax {i}
      ((mem _).mpr ⟨Finset.singleton_subset_iff.mpr hs, by simpa using bound i hs⟩)
  have many : n+1 ≤ u.card := by
    by_contra! hc
    have h' : (u.card : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hc
    have hh := Finset.sum_le_sum (s := u) (fun i hi => (single i hi).trans h.le)
    rw [Finset.sum_const, nsmul_eq_mul] at hh
    linarith [mul_le_mul_of_nonneg_right h' pl.le]
  obtain ⟨i, hi, hm⟩ := u.exists_min_image w (Finset.card_pos.mp (by omega))
  have top : b < w i + ∑ j ∈ t, w j := by
    by_contra! hbad
    have ht' : insert i t ∈ good := (mem _).mpr
      ⟨Finset.insert_subset (Finset.mem_sdiff.mp hi).1 ts, by
        rwa [Finset.sum_insert (Finset.mem_sdiff.mp hi).2]⟩
    have h' := hmax _ ht'
    rw [Finset.sum_insert (Finset.mem_sdiff.mp hi).2] at h'
    linarith [pos i (Finset.mem_sdiff.mp hi).1]
  have pair (j) (hj : j ∈ u.erase i) : b/2 ≤ w j := by
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hj
    by_contra! hbad
    have hij : ({j,i} : Finset ι) ∈ good := (mem _).mpr
      ⟨Finset.insert_subset (Finset.mem_sdiff.mp hu).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hi).1),
        by rw [Finset.sum_insert (by simpa using hne : j ∉ ({i} : Finset ι)),
            Finset.sum_singleton]; linarith [hm j hu]⟩
    have h' := hmax _ hij
    rw [Finset.sum_insert (by simpa using hne : j ∉ ({i} : Finset ι)),
        Finset.sum_singleton] at h'
    linarith [hm j hu]
  have hc : (n : ℝ) ≤ ((u.erase i).card : ℝ) := by
    rw [Finset.card_erase_of_mem hi]
    exact_mod_cast (show n ≤ u.card - 1 by omega)
  have hs := Finset.sum_le_sum pair
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ b/2 by linarith), u.sum_erase_add w hi]

#print axioms grouping
end ShortArcSpectral
