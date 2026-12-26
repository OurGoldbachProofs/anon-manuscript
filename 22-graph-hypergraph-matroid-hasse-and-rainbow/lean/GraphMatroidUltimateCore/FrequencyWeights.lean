import GraphMatroidUltimateCore.FrequencyPackets

namespace GraphMatroidUltimate

open Finset Equiv

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- A divisibility test using one translation orbit on each of two strata. -/
theorem frequencyCriterion (w : (K → K) → ℤ) (D : ℤ)
    (cyclic : ∀ z a, w (fun i => z (i+a)) = w z)
    (flat : D ∣ (p : ℤ) * ∑ t : K, w (fun _ => t))
    (other : ∀ z, D ∣ (p : ℤ)^2 * w z) :
    D ∣ ∑ x : FrequencyPair p, w (frequencyWord x) := by
  classical
  rw [← sum_filter_add_sum_filter_not _ frequencyConstant]
  apply dvd_add
  · refine frequencyPackets (G := K × K) (X := FrequencyPair p) _ frequencyTranslate frequencyTranslate_unit frequencyTranslate_comp
      ?_ (fun x _ => frequencyTranslate_free x) _ _ ?_
    · intro x hx a
      have h : frequencyConstant x := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
      rw [frequencyTranslate_word, frequencyTranslate_word, h i]
    · intro x hx
      have h : frequencyConstant x := (mem_filter.mp hx).2
      have e (a : K × K) : frequencyWord (frequencyTranslate a x) =
          fun _ => frequencyWord x 0 + a.2 := by
        funext i
        rw [frequencyTranslate_word, h i]
      simp_rw [e]
      rw [Fintype.sum_prod_type]
      change D ∣ ∑ _a : K, ∑ b : K, w (fun _ => frequencyWord x 0 + b)
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have eq := Equiv.sum_comp (Equiv.addLeft (frequencyWord x 0)) (fun t => w (fun _ => t))
      change (∑ b : K, w (fun _ => frequencyWord x 0 + b)) = _ at eq
      rw [eq]
      exact flat
  · refine frequencyPackets (G := K × K) (X := FrequencyPair p) _ frequencyRotate frequencyRotate_unit frequencyRotate_comp
      ?_ (fun x hx => frequencyRotate_free x (mem_filter.mp hx).2) _ _ ?_
    · intro x hx a
      refine mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hx).2 ?_⟩
      intro i
      have e := (h (i-a.1)).trans (h (0-a.1)).symm
      simpa only [frequencyRotate_word, sub_add_cancel] using e
    · intro x _
      have e (a : K × K) : w (frequencyWord (frequencyRotate a x)) = w (frequencyWord x) := by
        rw [show frequencyWord (frequencyRotate a x) = fun i => frequencyWord x (i+a.1)
          from funext (frequencyRotate_word a x), cyclic]
      simp_rw [e]
      rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, ← sq]
      exact other _

theorem frequencyFermat (n : K → ℤ) (h : (p : ℤ) ∣ ∑ t, n t) :
    (p : ℤ) ∣ ∑ t, (n t)^p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  simp only [Int.cast_sum, Int.cast_pow, ZMod.pow_card] at h ⊢
  exact h

/-- Includes frequency vectors whose total mass is an arbitrary multiple of the prime. -/
theorem frequencySquare (n : K → ℤ) (h : (p : ℤ) ∣ ∑ t, n t) :
    (p : ℤ)^2 ∣ frequencySum n := by
  refine frequencyCriterion (fun z => ∏ i, n (z i)) _ ?_ ?_ (fun _ => dvd_mul_right _ _)
  · exact fun z a => Equiv.prod_comp (Equiv.addRight a) (fun i => n (z i))
  · simp only [prod_const, card_univ, ZMod.card]
    rw [sq]
    exact mul_dvd_mul (dvd_refl _) (frequencyFermat n h)

theorem frequencyMass (n : K → ℤ) (h : ∑ t, n t = p) :
    (p : ℤ)^2 ∣ frequencySum n :=
  frequencySquare n (h ▸ dvd_refl (p : ℤ))

/-- Invariance under every invertible affine change of the frequency labels. -/
theorem frequencyAffine (n : K → ℤ) (a b : K) (ha : a ≠ 0) :
    frequencySum (fun t => n (a*t+b)) = frequencySum n := by
  let e := Equiv.mulLeft₀ a ha
  let f := Equiv.addRight b
  let r : Perm (Perm K) := (Equiv.mulLeft e).trans (Equiv.mulRight e⁻¹)
  let s : Perm (Perm K) := (Equiv.mulLeft (f*e)).trans (Equiv.mulRight e⁻¹)
  refine Fintype.sum_equiv (Equiv.prodCongr r s) _ _ ?_
  intro x
  refine Fintype.prod_equiv e _ _ fun i => congrArg n ?_
  change a * frequencyWord x i + b =
    f (e (x.2 (e.symm (e i)))) - e (x.1 (e.symm (e i))) - e i
  rw [Equiv.symm_apply_apply]
  change a * (x.2 i - x.1 i - i) + b = a * x.2 i + b - a * x.1 i - a * i
  ring

end GraphMatroidUltimate
