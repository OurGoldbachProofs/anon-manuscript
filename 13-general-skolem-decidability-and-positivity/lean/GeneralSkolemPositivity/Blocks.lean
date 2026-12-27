import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

open Finset

variable {I : Type*} {K : Type} [Field K]

def MinimalZero (y : I → K) (s : Finset I) : Prop :=
  s.Nonempty ∧ (∑ i ∈ s, y i) = 0 ∧ ∀ t ⊂ s, t.Nonempty → (∑ i ∈ t, y i) ≠ 0

/-- A partition is specified by its summation rule, valid for every integer test
function as well as the coefficient field. Indicator tests count each index once. -/
def Partitions (s : Finset I) (B : Finset (Finset I)) : Prop :=
  (∀ t ∈ B, t ⊆ s) ∧
    ∀ (M : Type) [AddCommMonoid M] (f : I → M), (∑ t ∈ B, ∑ i ∈ t, f i) = ∑ i ∈ s, f i

theorem extract_block {s : Finset I} {y : I → K} (hs : s.Nonempty)
    (hz : ∑ i ∈ s, y i = 0) : ∃ t ⊆ s, MinimalZero y t := by
  classical
  let F := s.powerset.filter (fun t => t.Nonempty ∧ ∑ i ∈ t, y i = 0)
  obtain ⟨t, ht, least⟩ := exists_min_image F card
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl s), hs, hz⟩⟩
  obtain ⟨hsub, hne, he⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp hsub
  refine ⟨t, ht', hne, he, ?_⟩
  intro u hu hn he'
  exact (card_lt_card hu).not_ge (least u
    (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans ht'), hn, he'⟩))

theorem partition_zero {s : Finset I} (y : I → K) (hz : ∑ i ∈ s, y i = 0) :
    ∃ B, Partitions s B ∧ ∀ t ∈ B, MinimalZero y t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · subst s
      exact ⟨∅, by simp [Partitions]⟩
    obtain ⟨t, ht, hm⟩ := extract_block hn hz
    have hrest : ∑ i ∈ s \ t, y i = 0 := by
      simpa [hm.2.1, hz] using (sum_sdiff (f := y) ht)
    obtain ⟨B, ⟨sub, split⟩, good⟩ := ih _ (sdiff_ssubset ht hm.1) hrest
    have hnot : t ∉ B := by
      obtain ⟨i, hi⟩ := hm.1
      exact fun h => (mem_sdiff.mp (sub t h hi)).2 hi
    refine ⟨insert t B, ⟨?_, ?_⟩, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · exact ht
      · exact (sub u h).trans sdiff_subset
    · intro M inst f
      rw [sum_insert hnot, split M f, add_comm, sum_sdiff ht]
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · exact hm
      · exact good u h

/-- A fixed degree and support-size range is understood. Take the maxima
over the finitely many support sizes before instantiating this interface. -/
structure UniformHeight (I : Type*) (K : Type) [Field K] where
  height : Finset I → (I → K) → ℝ
  radical : Finset I → (I → K) → ℝ
  A : ℝ
  B : ℝ
  disc : ℝ
  nonneg : 0 ≤ A
  estimate : ∀ (t : Finset I) (y : I → K), MinimalZero y t → (∀ i ∈ t, y i ≠ 0) →
    height t y ≤ A * (disc + radical t y) + B

variable {G : Type*} [AddCommGroup G]

structure Characters (I G K : Type*) [AddCommGroup G] [Field K] where
  val : I → G → K
  unit : ∀ i, val i 0 = 1
  shift : ∀ i x y, val i (x + y) = val i x * val i y

theorem char_nonzero (χ : Characters I G K) (i : I) (x : G) : χ.val i x ≠ 0 := by
  intro h
  have e := χ.shift i x (-x)
  simp [χ.unit, h] at e

def relation (χ : Characters I G K) (B : Finset (Finset I)) : AddSubgroup G where
  carrier := {m | ∀ s ∈ B, ∀ i ∈ s, ∀ j ∈ s, χ.val i m = χ.val j m}
  zero_mem' := by intro s _ i _ j _; rw [χ.unit, χ.unit]
  add_mem' := by
    intro x y hx hy s hs i hi j hj
    rw [χ.shift, χ.shift, hx s hs i hi j hj, hy s hs i hi j hj]
  neg_mem' := by
    intro x hx s hs i hi j hj
    apply mul_left_cancel₀ (char_nonzero χ i x)
    conv_rhs => lhs; rw [hx s hs i hi j hj]
    rw [← χ.shift, ← χ.shift, add_neg_cancel, χ.unit, χ.unit]

/-- Polynomial coefficients may change along a relation. Only the common
exponential multiplier is cancelled. -/
theorem coset_collapse (χ : Characters I G K) (P : I → G → K)
    (x m : G) (t : Finset I) {b : I} (common : ∀ i ∈ t, χ.val i m = χ.val b m) :
    (∑ i ∈ t, P i (x + m) * χ.val i (x + m)) = 0 ↔
    (∑ i ∈ t, P i (x + m) * χ.val i x) = 0 := by
  have e : (∑ i ∈ t, P i (x + m) * χ.val i (x + m)) =
      (∑ i ∈ t, P i (x + m) * χ.val i x) * χ.val b m := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [χ.shift, common i hi, mul_assoc]
  rw [e, mul_eq_zero, or_iff_left (char_nonzero χ b m)]

theorem polynomial_fibre (χ : Characters I G K) (P : I → G → K)
    (x m : G) (s : Finset I) (h : ∀ i ∈ s, χ.val i m = 1) :
    (∑ i ∈ s, P i (x + m) * χ.val i (x + m)) =
    ∑ i ∈ s, P i (x + m) * χ.val i x :=
  sum_congr rfl fun i hi => by rw [χ.shift, h i hi, mul_one]

def productCharacters {r : ℕ} (a : I → Fin r → Kˣ) :
    Characters I (Fin r → ℤ) K where
  val i x := ∏ j, ((a i j ^ x j : Kˣ) : K)
  unit i := by simp
  shift i x y := by simp [zpow_add, prod_mul_distrib]

def exponential (χ : Characters I G K) (c : I → K) (x : G) (i : I) : K :=
  c i * χ.val i x

theorem translate_zero {χ : Characters I G K} {c : I → K} {x v : G}
    {s : Finset I} {B : Finset (Finset I)} (part : Partitions s B)
    (blocks : ∀ t ∈ B, MinimalZero (exponential χ c x) t)
    (hv : v ∈ relation χ B) :
    ∑ i ∈ s, exponential χ c (x + v) i = 0 := by
  rw [← part.2 K]
  apply sum_eq_zero
  intro t ht
  obtain ⟨b, hb⟩ := (blocks t ht).1
  exact (coset_collapse χ (fun i _ => c i) x v t
    (fun i hi => hv t ht i hi b hb)).mpr (blocks t ht).2.1

theorem integer_intersection_iff (u : ℕ → ℤ) :
    (∀ n, 0 ≤ u n) ↔ ¬ ∃ n m : ℕ, u n = -(m : ℤ) - 1 := by
  constructor
  · rintro h ⟨n, m, he⟩
    have := h n
    omega
  · intro h n
    by_contra hn
    exact h ⟨n, (-u n - 1).toNat, by omega⟩

#print axioms extract_block
#print axioms partition_zero
#print axioms char_nonzero
#print axioms coset_collapse
#print axioms polynomial_fibre
#print axioms translate_zero
#print axioms integer_intersection_iff

end GeneralSkolemPositivity
