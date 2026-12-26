import GraphMatroidUltimateCore.FrequencyLabels

/-!
The affine-line correction for arbitrary frequency functions on the plane.
Lines are indexed by their slope (none for vertical) and intercept.
-/

noncomputable section
namespace GraphMatroidUltimate

open Finset Equiv
open scoped Classical

variable {p : ℕ}
local notation "K" => ZMod p

abbrev FrequencyLine (p : ℕ) := Option (ZMod p) × ZMod p

def frequencyCoord (s : Option K) (y : K × K) : K :=
  match s with
  | none => y.1
  | some m => y.2 - m*y.1

def frequencyOn (l : FrequencyLine p) (y : K × K) : Prop :=
  frequencyCoord l.1 y = l.2

variable [Fact p.Prime]

theorem frequencyPencil (y : K × K) :
    ∑ l : FrequencyLine p, frequencyI (frequencyOn l y) = (p : ℤ) + 1 := by
  rw [Fintype.sum_prod_type]
  simp only [frequencyOn, frequencyI_eq, sum_const, card_univ, Fintype.card_option,
    ZMod.card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]

theorem frequencyLine_size (l : FrequencyLine p) :
    ∑ y, frequencyI (frequencyOn l y) = (p : ℤ) := by
  obtain ⟨s, c⟩ := l
  rw [Fintype.sum_prod_type]
  cases s with
  | none =>
    rw [sum_comm]
    simp only [frequencyOn, frequencyCoord]
    have he (x : K) : frequencyI (x = c) = frequencyI (c = x) := congrArg frequencyI (propext eq_comm)
    simp only [he, frequencyI_eq, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  | some m =>
    simp [frequencyOn, frequencyCoord, frequencyI, sub_eq_iff_eq_add, ZMod.card]

theorem frequencyLine_unique {y z : K × K} (h : y ≠ z) {l k : FrequencyLine p}
    (ly : frequencyOn l y) (lz : frequencyOn l z)
    (ky : frequencyOn k y) (kz : frequencyOn k z) : l = k := by
  obtain ⟨s, c⟩ := l
  obtain ⟨t, d⟩ := k
  cases s <;> cases t <;> simp only [frequencyOn, frequencyCoord] at ly lz ky kz
  · rw [← ly, ← ky]
  · have eq := ly.trans lz.symm
    rw [eq] at ky
    exact False.elim (h (Prod.ext eq (sub_left_inj.mp (ky.trans kz.symm))))
  · have eq := ky.trans kz.symm
    rw [eq] at ly
    exact False.elim (h (Prod.ext eq (sub_left_inj.mp (ly.trans lz.symm))))
  · rename_i a b
    have hn : y.1-z.1 ≠ 0 := by
      intro he
      have eq := sub_eq_zero.mp he
      rw [eq] at ly
      exact h (Prod.ext eq (sub_left_inj.mp (ly.trans lz.symm)))
    have he : a*(y.1-z.1) = b*(y.1-z.1) := by
      rw [mul_sub, mul_sub, ← sub_eq_zero]
      have e : a*y.1 - a*z.1 - (b*y.1 - b*z.1) =
          (y.2-b*y.1)-(z.2-b*z.1)-((y.2-a*y.1)-(z.2-a*z.1)) := by abel
      rw [e, ly, lz, ky, kz, sub_self, sub_self, sub_self]
    have e := mul_right_cancel₀ hn he
    rw [e] at ly ⊢
    rw [← ly, ← ky]

def frequencySpanning (y : K → K × K) : Prop :=
  ¬∃ l : FrequencyLine p, ∀ i, frequencyOn l (y i)

theorem frequencyWord_correction (y : K → K × K) :
    frequencyI (frequencySpanning y) =
      1 - (∑ l : FrequencyLine p, frequencyI (∀ i, frequencyOn l (y i))) +
      p * ∑ u, frequencyI (∀ i, y i = u) := by
  by_cases h : ∀ i, y i = y 0
  · have hc : y = fun _ => y 0 := funext h
    rw [hc]
    have hn : ¬frequencySpanning (p := p) (fun _ => y 0) :=
      fun a => a ⟨(none, (y 0).1), fun _ => rfl⟩
    rw [show frequencyI (frequencySpanning (p := p) (fun _ => y 0)) = 0 by
      simp [frequencyI, hn]]
    simp only [forall_const, frequencyPencil, frequencyI_eq]
    ring
  obtain ⟨j, hj⟩ := not_forall.mp h
  have hz (u : K × K) : frequencyI (∀ i, y i = u) = 0 := by
    have h' : ¬∀ i, y i = u := fun e => hj ((e j).trans (e 0).symm)
    simp [frequencyI, h']
  simp only [hz, sum_const_zero, mul_zero, add_zero]
  by_cases hn : frequencySpanning y
  · have he (l : FrequencyLine p) : frequencyI (∀ i, frequencyOn l (y i)) = 0 := by
      have h' : ¬∀ i, frequencyOn l (y i) := fun e => hn ⟨l, e⟩
      simp [frequencyI, h']
    rw [sum_eq_zero (fun l _ => he l)]
    simp [frequencyI, hn]
  obtain ⟨l, hl⟩ := not_not.mp hn
  rw [sum_eq_single_of_mem l (mem_univ _) (by
    intro k _ hne
    have h' : ¬∀ i, frequencyOn k (y i) := by
      intro hk
      exact hne (frequencyLine_unique hj (hk j) (hk 0) (hl j) (hl 0))
    simp [frequencyI, h'])]
  simp [frequencyI, hn, hl]

theorem frequencyLine_square (q : K × K → K) (l : FrequencyLine p) :
    (p : ℤ)^2 ∣ frequencySum (frequencyHist q (frequencyOn l)) :=
  frequencyLabel_square _ _ (frequencyLine_size l)

end GraphMatroidUltimate
