module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Finset PowerSeries

/-- The leading Hankel matrix of order `N+1`, including the constant term. -/
noncomputable def hankel {R : Type*} [CommRing R] (N : ℕ) (f : PowerSeries R) :
    Matrix (Fin (N+1)) (Fin (N+1)) R :=
  Matrix.of fun i j => coeff (i.val + j.val) f

theorem map_hankel_det {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (N : ℕ) (f : PowerSeries R) :
    φ (hankel N f).det = (hankel N (PowerSeries.map φ f)).det := by
  rw [RingHom.map_det]
  rfl

theorem hankel_integral {R : Type*} [CommRing R] (N : ℕ) (f : PowerSeries ℤ) :
    ∃ z : ℤ, (hankel N (PowerSeries.map (Int.castRingHom R) f)).det = (z : R) :=
  ⟨(hankel N f).det, (map_hankel_det (Int.castRingHom R) N f).symm⟩

theorem hankel_int_lower {N : ℕ} {f : PowerSeries ℤ} (h : (hankel N f).det ≠ 0) :
    1 ≤ |(hankel N f).det| := Int.one_le_abs h

variable {K : Type*} [CommRing K]

/-- Evaluation of a finite recurrence at the `i`th shift. -/
noncomputable def hankelMoment (f : PowerSeries K) (r : ℕ) (a : ℕ → K) (i : ℕ) : K :=
  ∑ j ∈ range (r+1), coeff (i+j) f * a j

lemma hankel_row (N : ℕ) (f : PowerSeries K) (a : ℕ → K) (i : Fin (N+1)) :
    (hankel N f).mulVec (fun j => a j.val) i = hankelMoment f N a i.val :=
  Fin.sum_univ_eq_sum_range (fun j => coeff (i.val+j) f * a j) (N+1)

/-- Shift one recurrence against the other, changing the order of the two finite sums. -/
lemma hankel_pairing {f : PowerSeries K} {r N t : ℕ} {b : ℕ → K}
    (ht : t+r ≤ N) (hb : ∀ i ≤ N, hankelMoment f N b i = 0) (a : ℕ → K) :
    ∑ i ∈ range (N+1), hankelMoment f r a (t+i) * b i = 0 := by
  simp only [hankelMoment, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have h := hb (t+j) (by rw [mem_range] at hj; omega)
  rw [← zero_mul (a j), ← h, hankelMoment, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [show t+i+j = t+j+i by omega, mul_right_comm]

variable [IsDomain K]

lemma hankel_singular_iff (N : ℕ) (f : PowerSeries K) :
    (hankel N f).det = 0 ↔
      ∃ a : ℕ → K, (∃ j ≤ N, a j ≠ 0) ∧ ∀ i ≤ N, hankelMoment f N a i = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    let a : ℕ → K := fun j => if h : j < N+1 then v ⟨j,h⟩ else 0
    have hae : (fun j : Fin (N+1) => a j.val) = v := by
      funext j
      unfold a
      rw [dite_eq_left j.isLt]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    refine ⟨a, ⟨j.val, Nat.le_of_lt_succ j.isLt, ?_⟩, ?_⟩
    · exact (congrFun hae j).trans_ne hj
    · intro i hi
      let k : Fin (N+1) := ⟨i,Nat.lt_succ_of_le hi⟩
      change hankelMoment f N a k.val = 0
      rw [← hankel_row, hae, he]
      rfl
  · rintro ⟨a, ⟨j,hj,hj'⟩, ha⟩
    refine ⟨fun j => a j.val, fun he => hj' (congrFun he ⟨j,Nat.lt_succ_of_le hj⟩), ?_⟩
    funext i
    rw [hankel_row]
    exact ha i.val (Nat.le_of_lt_succ i.isLt)

/-- At the start of the singular tail the preceding size has no kernel.
Consequently every kernel vector later in the tail reaches at least this start. -/
lemma hankel_last_support {f : PowerSeries K} {r N : ℕ} (hr : r ≤ N)
    (hprev : ∀ k : ℕ, k+1 = r → (hankel k f).det ≠ 0)
    (hN : (hankel N f).det = 0) :
    ∃ (b : ℕ → K) (s : ℕ), r ≤ s ∧ s ≤ N ∧ b s ≠ 0 ∧
      (∀ j ≤ N, s < j → b j = 0) ∧ ∀ i ≤ N, hankelMoment f N b i = 0 := by
  classical
  obtain ⟨b,⟨j,hj,hb⟩,he⟩ := (hankel_singular_iff N f).mp hN
  let S := (range (N+1)).filter (fun j => b j ≠ 0)
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), hb⟩
  obtain ⟨s, hs, hm⟩ := exists_max_image S id ⟨j, hjS⟩
  obtain ⟨hsm,hbs⟩ := mem_filter.mp hs
  have hsN := Nat.le_of_lt_succ (mem_range.mp hsm)
  have ht : ∀ i ≤ N, s < i → b i = 0 := by
    intro i hi hsi
    by_contra hbi
    exact hsi.not_ge (hm i (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hbi⟩))
  refine ⟨b,s,?_,hsN,hbs,ht,he⟩
  by_contra! h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply hprev k rfl
  apply (hankel_singular_iff k f).mpr
  refine ⟨b, ⟨s, by omega, hbs⟩, ?_⟩
  intro i hi
  rw [← he i (by omega)]
  apply sum_subset (range_mono (by omega))
  intro m hm hmk
  rw [mem_range] at hm hmk
  rw [ht m (by omega) (by omega), mul_zero]

/-- A failure at shift n would pair nontrivially with a kernel vector of size n+1. -/
theorem hankel_recurrence {f : PowerSeries K} {r : ℕ}
    (hprev : ∀ k : ℕ, k+1 = r → (hankel k f).det ≠ 0)
    (htail : ∀ N ≥ r, (hankel N f).det = 0) :
    ∃ a : ℕ → K, a r ≠ 0 ∧ ∀ i, hankelMoment f r a i = 0 := by
  obtain ⟨a,s,hrs,hsr,hsa,_,ha⟩ := hankel_last_support le_rfl hprev (htail r le_rfl)
  obtain rfl : r = s := le_antisymm hrs hsr
  refine ⟨a,hsa,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ r
    · exact ha n hn
    obtain ⟨b,k,hrk,hkn,hbk,hz,hb⟩ := hankel_last_support (by omega : r ≤ n) hprev
      (htail n (by omega))
    have hp := hankel_pairing (t := n-k) (r := r) (by omega) hb a
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)), Nat.sub_add_cancel hkn] at hp
    · exact (mul_eq_zero.mp hp).resolve_right hbk
    · intro j hj hjk
      rw [mem_range] at hj
      rcases hjk.lt_or_gt with h | h
      · rw [ih (n-k+j) (by omega), zero_mul]
      · rw [hz j (by omega) h, mul_zero]

#print axioms map_hankel_det
#print axioms hankel_integral
#print axioms hankel_int_lower
#print axioms hankel_row
#print axioms hankel_pairing
#print axioms hankel_singular_iff
#print axioms hankel_last_support
#print axioms hankel_recurrence

end LehmerHedgehogAndHankelSystems
