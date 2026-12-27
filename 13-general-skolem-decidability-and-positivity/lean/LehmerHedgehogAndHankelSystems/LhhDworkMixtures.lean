module
public import LehmerHedgehogAndHankelSystems.LhhDworkProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries Finset

noncomputable section

variable (q : ℕ) [hq : Fact q.Prime]

/-- Factorial-cleared coefficients lie in the integer ring and have prescribed
residues at degree zero and every positive power of q. -/
def exponentialResidues (F : PowerSeries ℚ) (a b : ℤ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ_[q], (↑((n.factorial : ℚ) * coeff n F) : ℚ_[q]) = ↑z ∧
    (n = 0 → PadicInt.toZMod z = ↑a) ∧
    ∀ r : ℕ, 0 < r → n = q ^ r → PadicInt.toZMod z = ↑b

theorem artinProduct_residues (S : Finset ℕ) (G : ℕ → PowerSeries ℤ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hqS : q ∉ S) (hg : ∀ p ∈ S, constantCoeff (G p) = 0) :
    exponentialResidues q (∏ p ∈ S, artinArgument p (G p)) 1 (∑ p ∈ S, coeff 1 (G p)) := by
  obtain ⟨U,T,hu,ht,hc,he,hf⟩ := artinProduct_lift q S G hp hqS hg
  rw [hf]
  intro n
  refine ⟨clearedExpCoeff T n, ?_, ?_, ?_⟩
  · rw [← clearedExpCoeff_eq hu]
    change algebraMap ℚ ℚ_[q] _ = algebraMap ℤ_[q] ℚ_[q] _
    rw [clearedExpCoeff_map, he, clearedExpCoeff_map]
    rfl
  · intro hn
    rw [hn, clearedExpCoeff_residue q ht (dvd_zero q), pow_zero, Int.cast_one]
  intro r hr hn
  rw [hn, clearedExpCoeff_residue q ht (dvd_pow_self q hr.ne'), ZMod.pow_card_pow, hc, map_intCast]

lemma exponentialResidues_weighted {ι : Type*} {F : ι → PowerSeries ℚ}
    {a b : ι → ℤ} (s : Finset ι) (w : ι → ℤ)
    (h : ∀ i ∈ s, exponentialResidues q (F i) (a i) (b i)) :
    exponentialResidues q (∑ i ∈ s, (w i : PowerSeries ℚ) * F i)
      (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * b i) := by
  intro n
  choose! z hz using fun i hi => h i hi n
  refine ⟨∑ i ∈ s, (w i : ℤ_[q]) * z i, ?_, ?_, ?_⟩
  · rw [map_sum, Finset.mul_sum, Rat.cast_sum, PadicInt.coe_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [coeff_intCast_mul, mul_left_comm, Rat.cast_mul, Rat.cast_intCast, (hz i hi).1,
      PadicInt.coe_mul, PadicInt.coe_intCast]
  · intro hn
    rw [map_sum, Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul, map_intCast, (hz i hi).2.1 hn, Int.cast_mul]
  intro r hr hn
  rw [map_sum, Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, map_intCast, (hz i hi).2.2 r hr hn, Int.cast_mul]

lemma residue_valuation_bound {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b) (n : ℕ) :
    -(multiplicity q n.factorial : ℤ) ≤ padicValRat q (coeff n F) := by
  by_cases ha : coeff n F = 0
  · rw [ha, padicValRat.zero]
    omega
  obtain ⟨z, hz, _⟩ := h n
  have hv : 0 ≤ padicValRat q ((n.factorial : ℚ) * coeff n F) := by
    rw [← Padic.valuation_ratCast, hz]
    exact PadicInt.valuation_coe_nonneg
  rw [padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ha, padicValRat.of_nat] at hv
  omega

lemma residue_valuation_exact {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b)
    (ha : (a : ZMod q) ≠ 0) (hb : (b : ZMod q) ≠ 0)
    {r m : ℕ} (hr : 0 < r) (hm : m = q ^ r) (n : ℕ) (hn : n = 0 ∨ n = m) :
    coeff n F ≠ 0 ∧ padicValRat q (coeff n F) = -(multiplicity q n.factorial : ℤ) := by
  obtain ⟨z, hz, hz0, hz1⟩ := h n
  have hv : PadicInt.toZMod z ≠ 0 := by
    rcases hn with h0 | h1
    · exact (hz0 h0).trans_ne ha
    exact (hz1 r hr (h1.trans hm)).trans_ne hb
  obtain ⟨hne, he⟩ := padicValRat_of_unit_residue q hz hv
  have hc := right_ne_zero_of_mul hne
  rw [padicValRat.mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hc, padicValRat.of_nat] at he
  exact ⟨hc, by omega⟩

theorem residue_hankel_loss {F : PowerSeries ℚ} {a b : ℤ}
    (h : exponentialResidues q F a b)
    (ha : (a : ZMod q) ≠ 0) (hb : (b : ZMod q) ≠ 0)
    {r m : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let H : Matrix (Fin m) (Fin m) ℚ := fun i j => coeff (i.val + j.val) F
    H.det ≠ 0 ∧ ((q : ℤ) - 1) * padicValRat q H.det = -((m : ℤ) - 1) ^ 2 := by
  have he := hankel_prime_power_val_at q (fun n => coeff n F)
    (residue_valuation_bound q h) (residue_valuation_exact q h ha hb hr hm) hr hm
  have hm' : 1 ≤ m := hm.symm ▸ pow_pos hq.out.pos r
  have cost : ((q : ℤ) - 1) * multiplicity q m.factorial = (m : ℤ) - 1 := by
    have hv : (q - 1) * multiplicity q m.factorial = m - 1 := by
      rw [hm, prime_power_factorial_cost]
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub hq.out.one_le, ← Nat.cast_mul, hv, Nat.cast_sub hm']
  intro H
  refine ⟨he.1, ?_⟩
  have hh : padicValRat q H.det = -(((m - 1) * multiplicity q m.factorial : ℕ) : ℤ) := he.2
  rw [hh, Nat.cast_mul, Nat.cast_sub hm', Nat.cast_one, mul_neg, mul_left_comm, cost, sq]

/-- Integer linear combinations of arbitrary finite products. The two
noncancellation tests involve just the constant and linear coefficients. -/
theorem artinMixture_hankel_loss {ι : Type*} (I : Finset ι) (w : ι → ℤ)
    (S : ι → Finset ℕ) (G : ι → ℕ → PowerSeries ℤ)
    (hp : ∀ i ∈ I, ∀ p ∈ S i, Nat.Prime p) (hqS : ∀ i ∈ I, q ∉ S i)
    (hg : ∀ i ∈ I, ∀ p ∈ S i, constantCoeff (G i p) = 0)
    (h0 : (↑(∑ i ∈ I, w i) : ZMod q) ≠ 0)
    (h1 : (↑(∑ i ∈ I, w i * ∑ p ∈ S i, coeff 1 (G i p)) : ZMod q) ≠ 0)
    {r m : ℕ} (hr : 0 < r) (hm : m = q ^ r) :
    let F := ∑ i ∈ I, (w i : PowerSeries ℚ) * ∏ p ∈ S i, artinArgument p (G i p)
    let H : Matrix (Fin m) (Fin m) ℚ := fun i j => coeff (i.val + j.val) F
    H.det ≠ 0 ∧ ((q : ℤ) - 1) * padicValRat q H.det = -((m : ℤ) - 1) ^ 2 := by
  have he := exponentialResidues_weighted q I w
    (fun i hi => artinProduct_residues q (S i) (G i) (hp i hi) (hqS i hi) (hg i hi))
  exact residue_hankel_loss q he (by simpa only [mul_one] using h0) h1 hr hm

#print axioms artinProduct_residues
#print axioms exponentialResidues_weighted
#print axioms residue_valuation_bound
#print axioms residue_valuation_exact
#print axioms residue_hankel_loss
#print axioms artinMixture_hankel_loss

end
end LehmerHedgehogAndHankelSystems

