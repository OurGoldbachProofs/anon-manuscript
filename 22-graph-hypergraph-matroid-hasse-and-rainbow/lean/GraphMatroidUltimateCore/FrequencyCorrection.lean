import GraphMatroidUltimateCore.FrequencyLines

/-!
Summing the word correction and evaluating its singleton term. The divisibility
at a singleton is independent of the chosen plane function.
-/

noncomputable section
namespace GraphMatroidUltimate

open Finset Equiv
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def frequencyDelta (t : K) : ℤ := frequencyI (0 = t)

theorem frequencyOnce (n : K → ℤ) : (p : ℤ) ∣ frequencySum n := by
  refine frequencyCriterion (fun z => ∏ i, n (z i)) _ ?_ (dvd_mul_right _ _) ?_
  · exact fun z a => Equiv.prod_comp (Equiv.addRight a) (fun i => n (z i))
  · exact fun _ => dvd_mul_of_dvd_left (by rw [sq]; exact dvd_mul_right _ _) _

theorem frequencySingleton (q : K × K → K) (u : K × K) :
    frequencySum (frequencyHist q (fun y => y = u)) = frequencySum (frequencyDelta (p := p)) := by
  rw [← frequencyAffine (frequencyHist q (fun y => y = u)) 1 (q u) one_ne_zero]
  have e : (fun t => frequencyHist q (fun y => y = u) (1*t + q u)) = frequencyDelta := by
    funext t
    rw [frequencyHist, sum_eq_single_of_mem u (mem_univ _) (by
      intro y _ h
      simp [frequencyI, h])]
    simp [frequencyDelta, frequencyI, eq_comm]
  rw [e]

theorem frequencySelect_linear {X Y : Type*} [Fintype X] [Fintype Y]
    (q : Y → K) (w : X → (K → Y) → ℤ) :
    frequencySelect q (fun y => ∑ x, w x y) = ∑ x, frequencySelect q (w x) := by
  simp only [frequencySelect, Finset.mul_sum]
  rw [sum_comm]

theorem frequencySelect_add {Y : Type*} [Fintype Y] (q : Y → K)
    (a b c : (K → Y) → ℤ) (m : ℤ) :
    frequencySelect q (fun y => a y - b y + m*c y) =
      frequencySelect q a - frequencySelect q b + m*frequencySelect q c := by
  simp only [frequencySelect, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  ring

def frequencyGoodCount (q : K × K → K) : ℤ :=
  Nat.card {xy : FrequencyPair p × (K → K × K) //
    (∀ i, q (xy.2 i) = frequencyWord xy.1 i) ∧ frequencySpanning xy.2}

/-- The incidence correction, evaluated over every pair of permutations. -/
theorem frequencyCorrection (q : K × K → K) :
    frequencyGoodCount q =
      frequencySum (frequencyHist q (fun _ => True)) -
        (∑ l : FrequencyLine p, frequencySum (frequencyHist q (frequencyOn l))) +
      p * ∑ u : K × K, frequencySum (frequencyHist q (fun y => y = u)) := by
  rw [frequencyGoodCount, ← frequencySelect_card q frequencySpanning]
  simp_rw [frequencyWord_correction]
  rw [frequencySelect_add q (fun _ => 1)
    (fun y => ∑ l : FrequencyLine p, frequencyI (∀ i, frequencyOn l (y i)))
    (fun y => ∑ u : K × K, frequencyI (∀ i, y i = u)) p,
    frequencySelect_linear q (fun l y => frequencyI (∀ i, frequencyOn l (y i))),
    frequencySelect_linear q (fun u y => frequencyI (∀ i, y i = u))]
  simp only [frequencyLabel_count, forall_const]
  rw [show frequencyI True = 1 by simp [frequencyI]]

theorem frequencyPoint_fourth (q : K × K → K) :
    (p : ℤ)^4 ∣ (p : ℤ) * ∑ u : K × K, frequencySum (frequencyHist q (fun y => y = u)) := by
  simp only [frequencySingleton, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    Nat.cast_mul]
  obtain ⟨m, h⟩ := frequencyOnce (frequencyDelta (p := p))
  rw [h]
  exact ⟨m, by ring⟩

theorem frequencyGood_square (q : K × K → K) :
    (p : ℤ)^2 ∣ frequencyGoodCount q := by
  rw [frequencyCorrection]
  refine dvd_add (dvd_sub ?_ (dvd_sum fun l _ => frequencyLine_square q l))
    (dvd_trans (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 4)) (frequencyPoint_fourth q))
  apply frequencySquare
  rw [frequencyHist_total]
  simp [frequencyI, ZMod.card]

end GraphMatroidUltimate
