import GraphMatroidUltimateCore.FrequencyWeights

/-!
Exact first digit for an arbitrary integer frequency vector. Nonfree orbits
are parametrized by a nonzero slope different from minus one and two offsets.
-/

noncomputable section
namespace GraphMatroidUltimate

open Finset Equiv Function
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

abbrev frequencySlopes (p : ℕ) := {d : ZMod p // d ≠ 0 ∧ d + 1 ≠ 0}


theorem frequencySlopes_card :
    Fintype.card (frequencySlopes p) = p-2 := by
  unfold frequencySlopes
  rw [Fintype.card_subtype]
  have he : (univ.filter fun d : K => d ≠ 0 ∧ d+1 ≠ 0) = (univ.erase (0 : K)).erase (-1) := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    simp only [Ne, eq_neg_iff_add_eq_zero]
    exact and_comm
  rw [he, card_erase_of_mem (mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.sub_sub]

def frequencyAffinePair (a : frequencySlopes p × K × K) : FrequencyPair p :=
  (Equiv.addRight a.2.1 * Equiv.mulLeft₀ a.1.val a.1.property.1,
   Equiv.addRight (a.2.1+a.2.2) * Equiv.mulLeft₀ (a.1.val+1) a.1.property.2)

theorem frequencyAffine_word (a : frequencySlopes p × K × K) (i : K) :
    frequencyWord (frequencyAffinePair a) i = a.2.2 := by
  change (a.1.val+1)*i+(a.2.1+a.2.2) - (a.1.val*i+a.2.1) - i = a.2.2
  ring

theorem frequencyAffine_injective :
    Injective (frequencyAffinePair (p := p)) := by
  intro a b e
  have he (i : K) : a.1.val*i+a.2.1 = b.1.val*i+b.2.1 :=
    congrArg (fun y : FrequencyPair p => y.1 i) e
  have h0 : a.2.1 = b.2.1 := by simpa using he 0
  have h1 : a.1.val = b.1.val := by simpa [h0] using he 1
  have h2 := congrArg (fun y : FrequencyPair p => frequencyWord y 0) e
  rw [frequencyAffine_word, frequencyAffine_word] at h2
  exact Prod.ext (Subtype.ext h1) (Prod.ext h0 h2)

theorem frequencyAffine_back (x : FrequencyPair p) (d : K)
    (hd : ∀ i, x.1 i = d*i+x.1 0) (hz : frequencyConstant x) :
    x ∈ Set.range frequencyAffinePair := by
  have h : ∀ i, x.2 i = (d+1)*i+(x.1 0+frequencyWord x 0) := by
    intro i
    have e : x.2 i - x.1 i - i = frequencyWord x 0 := hz i
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, hd] at e
    rw [e]
    ring
  have h0 : d ≠ 0 := by
    intro ne
    have e := hd 1
    rw [ne, zero_mul, zero_add] at e
    exact one_ne_zero (x.1.injective e)
  have h1 : d+1 ≠ 0 := by
    intro ne
    have e : x.2 1 = x.2 0 := by rw [h 1, h 0, ne, zero_mul, zero_mul]
    exact one_ne_zero (x.2.injective e)
  refine ⟨(⟨d,h0,h1⟩,x.1 0,frequencyWord x 0), ?_⟩
  exact Prod.ext (Perm.ext fun i => (hd i).symm) (Perm.ext fun i => (h i).symm)

theorem frequencyAffine_closed (a : K × K) (x : FrequencyPair p)
    (h : x ∈ Set.range frequencyAffinePair) :
    frequencyRotate a x ∈ Set.range frequencyAffinePair := by
  obtain ⟨b, rfl⟩ := h
  refine frequencyAffine_back _ b.1.val ?_ ?_
  · intro i
    change b.1.val*(i+a.1)+b.2.1+a.2 =
      b.1.val*i + (b.1.val*(0+a.1)+b.2.1+a.2)
    ring
  · intro i
    rw [frequencyRotate_word, frequencyRotate_word, frequencyAffine_word, frequencyAffine_word]

theorem frequencyAffine_free (x : FrequencyPair p) (h : x ∉ Set.range frequencyAffinePair) :
    Injective (fun a => frequencyRotate a x) := by
  by_cases hz : frequencyConstant x
  · intro a b e
    have he (i : K) : x.1 (i+a.1)+a.2 = x.1 (i+b.1)+b.2 :=
      congrArg (fun y : FrequencyPair p => y.1 i) e
    have h1 : a.1 = b.1 := by
      by_contra ne
      let d := (b.2-a.2)/(a.1-b.1)
      have hd : d*(a.1-b.1) = b.2-a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
      have ht : ∀ i, (x.1 (i+(a.1-b.1)) - d*(i+(a.1-b.1))) = x.1 i - d*i := by
        intro i
        have u := he (i-b.1)
        rw [sub_add_cancel, ← show i+(a.1-b.1) = i-b.1+a.1 by abel] at u
        rw [mul_add, hd, eq_sub_iff_add_eq.mpr u]
        abel
      have hc := frequencyPeriod (fun i => x.1 i - d*i) _ (sub_ne_zero.mpr ne) ht
      apply h
      apply frequencyAffine_back _ d _ hz
      intro i
      have u := hc i
      rw [mul_zero, sub_zero, sub_eq_iff_eq_add, add_comm] at u
      exact u
    have u := he 0
    rw [h1] at u
    exact Prod.ext h1 (add_left_cancel u)
  · exact frequencyRotate_free x hz

end GraphMatroidUltimate
