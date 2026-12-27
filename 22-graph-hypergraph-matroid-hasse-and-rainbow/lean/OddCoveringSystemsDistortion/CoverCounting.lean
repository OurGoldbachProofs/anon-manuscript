import Mathlib
import OddCoveringSystemsDistortion.CoverDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- The value of the generating polynomial of one class, over a period of size Q. -/
def classMoment {K : Type*} [CommSemiring K] (z : K) (Q : ℕ) (c : Class) : K :=
  ∑ n ∈ Finset.range Q, if n % c.2 = c.1 % c.2 then z ^ n else 0

theorem classMoment_blocks {K : Type*} [CommSemiring K] (z : K)
    {c : Class} (hm : 0 < c.2) (t : ℕ) :
    classMoment z (c.2 * t) c =
      z ^ (c.1 % c.2) * ∑ j ∈ Finset.range t, (z ^ c.2) ^ j := by
  induction t with
  | zero => simp [classMoment]
  | succ t ih =>
    unfold classMoment at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    calc
      _ = ∑ i ∈ Finset.range c.2,
          if i = c.1 % c.2 then z ^ (c.2 * t + i) else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
      _ = z ^ (c.2 * t + c.1 % c.2) :=
        Finset.sum_ite_eq_of_mem' _ _ (fun i => z ^ (c.2 * t + i))
          (Finset.mem_range.mpr (Nat.mod_lt _ hm))
      _ = _ := by rw [pow_add, pow_mul, mul_comm]

theorem classMoment_formula {K : Type*} [CommSemiring K] (z : K)
    {Q : ℕ} {c : Class} (hm : 0 < c.2) (hd : c.2 ∣ Q) :
    classMoment z Q c =
      z ^ (c.1 % c.2) * ∑ j ∈ Finset.range (Q / c.2), (z ^ c.2) ^ j := by
  have h := classMoment_blocks z hm (Q / c.2)
  rw [Nat.mul_div_cancel' hd] at h
  exact h

theorem classMoment_sum {K : Type*} [CommSemiring K] (z : K) (Q : ℕ) (L : List Class) :
    (L.map (classMoment z Q)).sum =
      ∑ n ∈ Finset.range Q, z ^ n * (classCount L n : K) := by
  induction L with
  | nil => simp [classCount]
  | cons c L ih =>
    rw [List.map_cons, List.sum_cons, ih, add_comm]
    unfold classMoment
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [classCount_cons, Nat.cast_add, mul_add]
    split <;> simp

theorem classMoment_one {Q : ℕ} {c : Class} (hm : 0 < c.2) (hd : c.2 ∣ Q) :
    classMoment (1 : ℚ) Q c = Q * (1 / (c.2 : ℚ)) := by
  rw [classMoment_formula _ hm hd]
  simp [Nat.cast_div_charZero hd, div_eq_mul_inv]

theorem total_classCount {Q : ℕ} {L : List Class} (hp : Proper L)
    (hd : ∀ c ∈ L, c.2 ∣ Q) :
    (∑ n ∈ Finset.range Q, (classCount L n : ℚ)) = Q * reciprocalSum L := by
  have h : L.map (classMoment (1 : ℚ) Q) = L.map (fun c => Q * (1 / (c.2 : ℚ))) := by
    refine List.map_congr_left fun c hc => ?_
    exact classMoment_one (lt_of_lt_of_le (by decide) (hp c hc)) (hd c hc)
  have hs := classMoment_sum (1 : ℚ) Q L
  rw [h, List.sum_map_mul_left _ (fun c : Class => 1 / (c.2 : ℚ))] at hs
  simpa [reciprocalSum] using hs.symm

theorem mean_classCount {L : List Class} (hp : Proper L) :
    (∑ n ∈ Finset.range (period L), (classCount L n : ℚ)) /
        (period L : ℚ) = reciprocalSum L := by
  have hQ : (period L : ℚ) ≠ 0 := by exact_mod_cast (period_pos hp).ne'
  rw [total_classCount hp (fun _ h => modulus_dvd_period h), mul_div_cancel_left₀ _ hQ]

theorem constantCount_sum {L : List Class} {k : ℕ} (hp : Proper L)
    (h : ∀ n, classCount L n = k) :
    reciprocalSum L = (k : ℚ) := by
  have hQ : (period L : ℚ) ≠ 0 := by exact_mod_cast (period_pos hp).ne'
  rw [← mean_classCount hp]
  simp [h, mul_div_cancel_left₀ _ hQ]

theorem reciprocalSum_lower {L : List Class} (hp : Proper L) {k : ℕ}
    (h : ∀ n, k ≤ classCount L n) : (k : ℚ) ≤ reciprocalSum L := by
  have hQ : (0 : ℚ) < period L := by exact_mod_cast period_pos hp
  rw [← mean_classCount hp, le_div_iff₀ hQ, mul_comm]
  calc
    _ = ∑ _n ∈ Finset.range (period L), (k : ℚ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun n _ => Nat.cast_le.mpr (h n)

theorem reciprocalSum_upper {L : List Class} (hp : Proper L) {k : ℕ}
    (h : ∀ n, classCount L n ≤ k) : reciprocalSum L ≤ (k : ℚ) := by
  have hQ : (0 : ℚ) < period L := by exact_mod_cast period_pos hp
  rw [← mean_classCount hp, div_le_iff₀ hQ, mul_comm]
  calc
    _ ≤ ∑ _n ∈ Finset.range (period L), (k : ℚ) :=
      Finset.sum_le_sum fun n _ => Nat.cast_le.mpr (h n)
    _ = _ := by simp

theorem constantCount_of_lower {L : List Class} (hp : Proper L) {k : ℕ}
    (h : ∀ n, k ≤ classCount L n) (he : reciprocalSum L = (k : ℚ)) :
    ∀ n, classCount L n = k := by
  have hs : (∑ _n ∈ Finset.range (period L), (k : ℚ)) =
      ∑ n ∈ Finset.range (period L), (classCount L n : ℚ) := by
    rw [total_classCount hp (fun _ hc => modulus_dvd_period hc), he]
    simp
  have hi := (Finset.sum_eq_sum_iff_of_le (fun n _ => Nat.cast_le.mpr (h n))).mp hs
  intro n
  have hn := hi (n % period L) (Finset.mem_range.mpr (Nat.mod_lt _ (period_pos hp)))
  rw [classCount_mod (fun _ hc => modulus_dvd_period hc)] at hn
  exact_mod_cast hn.symm

theorem constantCount_of_upper {L : List Class} (hp : Proper L) {k : ℕ}
    (h : ∀ n, classCount L n ≤ k) (he : reciprocalSum L = (k : ℚ)) :
    ∀ n, classCount L n = k := by
  have hs : (∑ n ∈ Finset.range (period L), (classCount L n : ℚ)) =
      ∑ _n ∈ Finset.range (period L), (k : ℚ) := by
    rw [total_classCount hp (fun _ hc => modulus_dvd_period hc), he]
    simp
  have hi := (Finset.sum_eq_sum_iff_of_le (fun n _ => Nat.cast_le.mpr (h n))).mp hs
  intro n
  have hn := hi (n % period L) (Finset.mem_range.mpr (Nat.mod_lt _ (period_pos hp)))
  rw [classCount_mod (fun _ hc => modulus_dvd_period hc)] at hn
  exact_mod_cast hn

theorem density_reciprocalSum {L : List Class} (hp : Proper L) :
    1 ≤ density L (period L) + reciprocalSum L := by
  have hQ : (0 : ℚ) < period L := by exact_mod_cast period_pos hp
  rw [density, ← mean_classCount hp, ← add_div, le_div_iff₀ hQ, one_mul]
  calc
    _ = ∑ _n ∈ Finset.range (period L), (1 : ℚ) := by simp
    _ ≤ ∑ n ∈ Finset.range (period L),
        ((if classCount L n = 0 then (1 : ℚ) else 0) + (classCount L n : ℚ)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      split
      · simp [*]
      · rw [zero_add]
        exact_mod_cast Nat.pos_of_ne_zero (by assumption : classCount L n ≠ 0)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      have hU : ((Finset.range (period L)).filter (fun n => classCount L n = 0)) =
          uncovered L (period L) := by
        ext n
        rw [Finset.mem_filter, Finset.mem_range, uncovered_iff]
      simp [hU]

theorem one_le_reciprocalSum {L : List Class} (hp : Proper L) (h : Covers L) :
    1 ≤ reciprocalSum L := by
  simpa using reciprocalSum_lower hp ((covers_iff_count L).mp h)

theorem exactCover_of_sum_one {L : List Class} (hp : Proper L) (h : Covers L)
    (he : reciprocalSum L = 1) : ExactCover L :=
  constantCount_of_lower hp ((covers_iff_count L).mp h) (by simpa using he)

theorem disjoint_of_sum_one {L : List Class} (hp : Proper L) (h : Covers L)
    (he : reciprocalSum L = 1) : DisjointClasses L :=
  ((exactCover_iff L).mp (exactCover_of_sum_one hp h he)).2

theorem reciprocalSum_eq_one_iff {L : List Class} (hp : Proper L) (h : Covers L) :
    reciprocalSum L = 1 ↔ ExactCover L := by
  refine ⟨exactCover_of_sum_one hp h, fun he => ?_⟩
  simpa using constantCount_sum hp (show ∀ n, classCount L n = 1 from he)


/-- Convert integer representatives to their natural residues, preserving list positions. -/
def reduceResidues (A : List (ℤ × ℕ)) : List Class :=
  A.map fun c => ((c.1 % (c.2 : ℤ)).toNat, c.2)

theorem reduceResidues_moduli (A : List (ℤ × ℕ)) :
    (reduceResidues A).map Prod.snd = A.map Prod.snd := by
  rw [reduceResidues, List.map_map]
  rfl

theorem reduceResidues_proper {A : List (ℤ × ℕ)} (h : ∀ c ∈ A, 2 ≤ c.2) :
    Proper (reduceResidues A) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact h d hd

theorem reduceResidues_count {A : List (ℤ × ℕ)} (h : ∀ c ∈ A, 2 ≤ c.2) (z : ℤ) :
    classCountInt (reduceResidues A) z =
      A.countP (fun c => z % (c.2 : ℤ) == c.1 % (c.2 : ℤ)) := by
  rw [classCountInt, reduceResidues, List.countP_map]
  apply List.countP_congr
  intro c hc
  have hm : (c.2 : ℤ) ≠ 0 := by
    have h2 := h c hc
    omega
  simp [Function.comp_apply, Int.toNat_of_nonneg (Int.emod_nonneg _ hm)]

theorem covers_reduceResidues {A : List (ℤ × ℕ)} (h : ∀ c ∈ A, 2 ≤ c.2) :
    Covers (reduceResidues A) ↔
      ∀ z : ℤ, ∃ c ∈ A, z % (c.2 : ℤ) = c.1 % (c.2 : ℤ) := by
  have hi : CoversInt (reduceResidues A) ↔ ∀ z, 0 < classCountInt (reduceResidues A) z := by
    simp [CoversInt, classCountInt, List.countP_pos_iff]
  rw [covers_iff_int (reduceResidues_proper h), hi]
  simp [reduceResidues_count h, List.countP_pos_iff]

def disjointPair (c d : Class) : Prop :=
  ∀ z : ℤ, z % (c.2 : ℤ) = (c.1 : ℤ) % (c.2 : ℤ) →
    z % (d.2 : ℤ) ≠ (d.1 : ℤ) % (d.2 : ℤ)

theorem pairwise_iff_int (L : List Class) :
    L.Pairwise disjointPair ↔ ∀ z, classCountInt L z ≤ 1 := by
  induction L with
  | nil => simp [classCountInt]
  | cons c L ih =>
    rw [List.pairwise_cons, ih]
    have hc (z : ℤ) : classCountInt (c :: L) z = classCountInt L z +
        if z % (c.2 : ℤ) = (c.1 : ℤ) % (c.2 : ℤ) then 1 else 0 := by
      simp only [classCountInt, List.countP_cons, beq_iff_eq]
    have hz (z : ℤ) : classCountInt L z = 0 ↔
        ∀ d ∈ L, z % (d.2 : ℤ) ≠ (d.1 : ℤ) % (d.2 : ℤ) := by
      simp [classCountInt, List.countP_eq_zero]
    constructor
    · rintro ⟨hpair, htail⟩ z
      rw [hc]
      split
      · rename_i he
        rw [(hz z).mpr (fun d hd => hpair d hd z he), zero_add]
      · simpa using htail z
    · intro h
      constructor
      · intro d hd z he
        have ht := h z
        rw [hc] at ht
        simp only [he, ↓reduceIte] at ht
        exact ((hz z).mp (by omega)) d hd
      · intro z
        have ht := h z
        rw [hc] at ht
        omega

theorem pairwise_iff_disjoint {L : List Class} (hp : Proper L) :
    L.Pairwise disjointPair ↔ DisjointClasses L := by
  rw [pairwise_iff_int]
  constructor
  · intro h n
    rw [← classCountInt_natCast]
    exact h n
  · intro h z
    rw [← classCountInt_mod hp]
    exact h _

theorem pairwise_of_sum_one {L : List Class} (hp : Proper L) (h : Covers L)
    (he : reciprocalSum L = 1) : L.Pairwise disjointPair :=
  (pairwise_iff_disjoint hp).mpr (disjoint_of_sum_one hp h he)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.classMoment_blocks
#print axioms OddCoveringSystemsDistortion.classMoment_formula
#print axioms OddCoveringSystemsDistortion.classMoment_sum
#print axioms OddCoveringSystemsDistortion.classMoment_one
#print axioms OddCoveringSystemsDistortion.total_classCount
#print axioms OddCoveringSystemsDistortion.mean_classCount
#print axioms OddCoveringSystemsDistortion.constantCount_sum
#print axioms OddCoveringSystemsDistortion.reciprocalSum_lower
#print axioms OddCoveringSystemsDistortion.reciprocalSum_upper
#print axioms OddCoveringSystemsDistortion.constantCount_of_lower
#print axioms OddCoveringSystemsDistortion.constantCount_of_upper
#print axioms OddCoveringSystemsDistortion.density_reciprocalSum
#print axioms OddCoveringSystemsDistortion.one_le_reciprocalSum
#print axioms OddCoveringSystemsDistortion.exactCover_of_sum_one
#print axioms OddCoveringSystemsDistortion.disjoint_of_sum_one
#print axioms OddCoveringSystemsDistortion.reciprocalSum_eq_one_iff
#print axioms OddCoveringSystemsDistortion.reduceResidues_moduli
#print axioms OddCoveringSystemsDistortion.reduceResidues_proper
#print axioms OddCoveringSystemsDistortion.reduceResidues_count
#print axioms OddCoveringSystemsDistortion.covers_reduceResidues
#print axioms OddCoveringSystemsDistortion.pairwise_iff_int
#print axioms OddCoveringSystemsDistortion.pairwise_iff_disjoint
#print axioms OddCoveringSystemsDistortion.pairwise_of_sum_one
