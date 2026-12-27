module

public import SymmetricTableauxAndCodingBounds.SymRows
public import SymmetricTableauxAndCodingBounds.SymNewton

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Lattice

open Finset
variable {m k : ℕ} {R : Type*} [CommRing R]

def support (p : Line m k) := univ.filter fun i : Fin m => p i.castSucc < p i.succ

def count (s : Finset (Fin m)) (t : Fin (m+1)) := #(s.filter (·.val < t.val))

lemma count_succ (s : Finset (Fin m)) (i : Fin m) :
    count s i.succ = count s i.castSucc + if i ∈ s then 1 else 0 := by
  unfold count
  by_cases h : i ∈ s
  · have g : s.filter (·.val < i.succ.val) = insert i (s.filter (·.val < i.castSucc.val)) := by
      ext j
      simp only [mem_filter,mem_insert,Fin.val_castSucc,Fin.val_succ]
      by_cases he : j = i
      · simp [he,h]
      have : j.val ≠ i.val := mt Fin.ext he
      rw [or_iff_right he]
      exact and_congr_right fun _ => by omega
    rw [g,card_insert_of_notMem (by simp), ite_eq_left h]
  · rw [ite_eq_right h,add_zero]
    congr 1
    ext j
    simp only [mem_filter,Fin.val_castSucc,Fin.val_succ]
    by_cases he : j = i
    · simp [he,h]
    have : j.val ≠ i.val := mt Fin.ext he
    exact and_congr_right fun _ => by omega

lemma count_last (s : Finset (Fin m)) : count s (Fin.last m) = s.card := by
  simp [count]

lemma count_zero (s : Finset (Fin m)) : count s 0 = 0 := by simp [count]

def traceLine (s : Finset (Fin m)) (hs : s.card = k) : Line m k :=
  fun t => ⟨count s t, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq hs)⟩

lemma trace_good (s : Finset (Fin m)) (hs : s.card = k) : good true 0 k (traceLine s hs) := by
  refine ⟨count_zero s, (count_last s).trans hs, fun i => ?_⟩
  simp only [step, traceLine,count_succ]
  split <;> omega

lemma trace_support (s : Finset (Fin m)) (hs : s.card = k) : support (traceLine s hs) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [support, Fin.lt_def,traceLine,count_succ,h]

lemma support_count {p : Line m k} (h : good true 0 k p) (t : Fin (m+1)) :
    count (support p) t = (p t).val := by
  induction t using Fin.induction with
  | zero => rw [count_zero,h.1]
  | succ t ih =>
    rw [count_succ,ih]
    have := (h.2.2 t).1
    have := (h.2.2 t).2 rfl
    simp only [support, mem_filter, mem_univ, true_and]
    split <;> omega

lemma strict_monomial {p : Line m k} (h : good true 0 k p) (x : Fin m → R) :
    mon x p = ∏ i ∈ support p, x i := by
  rw [mon, support, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  have := (h.2.2 i).1
  have := (h.2.2 i).2 rfl
  split
  · rw [show (p i.succ).val - (p i.castSucc).val = 1 by omega, pow_one]
  · rw [show (p i.succ).val - (p i.castSucc).val = 0 by omega, pow_zero]

/-- Strict paths and the elementary polynomials in Newton's identities agree. -/
theorem elementary_eq (x : Fin m → R) (k : ℕ) :
    elementary x k = Symmetric.elementary x k := by
  classical
  simp only [elementary,row,not_lt.mpr (Int.natCast_nonneg k),
    ↓reduceIte,Int.toNat_natCast,weigh,Symmetric.elementary]
  rw [← sum_filter]
  refine sum_bij' (fun p _ => support p)
    (fun s h => traceLine s (mem_powersetCard_univ.mp h)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := (mem_filter.mp hp).2
    rw [mem_powersetCard_univ, ← count_last, support_count h, h.2.1]
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,trace_good _ _⟩
  · exact fun p h => funext fun t => Fin.ext (support_count (mem_filter.mp h).2 t)
  · exact fun _ _ => trace_support _ _
  · exact fun _ h => strict_monomial (mem_filter.mp h).2 x

end SymmetricTableauxAndCodingBounds.Lattice
