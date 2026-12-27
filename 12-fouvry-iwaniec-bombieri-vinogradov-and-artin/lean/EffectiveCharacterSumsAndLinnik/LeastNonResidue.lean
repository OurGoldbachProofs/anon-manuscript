import EffectiveCharacterSumsAndLinnik.ConductorInequalities
import Mathlib.NumberTheory.LegendreSymbol.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

theorem prime_detected (hz : ZetaWeights) (hd : TwistedWeights)
    {p : ℕ} [NeZero p] (hp : 3000 ≤ p) (χ : DirichletCharacter ℂ p)
    (hc : χ.IsPrimitive) (hne : χ ≠ 1) :
    ∃ l : ℕ, l.Prime ∧ (l : ℝ) ≤ (Real.log p)^2 ∧ χ l ≠ 1 := by
  by_contra! h
  let s := Real.log p
  have hs : 8 ≤ s := log_cutoff hp
  have he (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊s^2⌋₊) :
      ArithmeticFunction.vonMangoldt n * (χ n).re =
      ArithmeticFunction.vonMangoldt n * 1 := by
    by_cases e : ArithmeticFunction.vonMangoldt n = 0
    · rw [e, zero_mul, zero_mul]
    obtain ⟨l,hl,k,_,hlp,_,rfl⟩ := (isPrimePow_nat_iff_bounded n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp e)
    have hb : (l : ℝ) ≤ s^2 :=
      (Nat.cast_le.mpr (hl.trans (Finset.mem_Icc.mp hn).2)).trans (Nat.floor_le (sq_nonneg s))
    rw [Nat.cast_pow, map_pow χ, h l hlp hb, one_pow, Complex.one_re]
  have w : logTest (s^2) (fun n => (χ n).re) = logTest (s^2) (fun _ => 1) :=
    Finset.sum_congr rfl fun n hn => by rw [he n hn]
  have v : linearTest (s^2) (fun n => (χ n).re) = linearTest (s^2) (fun _ => 1) :=
    Finset.sum_congr rfl fun n hn => by rw [he n hn]
  obtain ⟨l,u⟩ := hz s hs
  obtain ⟨B,b,z,t⟩ := hd p χ hc hne s hs
  rw [w] at t
  rw [v] at z
  have hh : (1-1/s)^2 * B ≤ s/2-Real.log (s^2)+7/6 := by
    change _ ≤ s/2-_ - _ at z
    linarith only [u,z]
  exact (strict_weight_gap hs b hh).not_ge (l.trans t)

theorem power_character {p k : ℕ} [hp : Fact p.Prime] (hk : 1 < Nat.gcd k (p-1)) :
    ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ≠ 1 ∧ orderOf χ = Nat.gcd k (p-1) := by
  let e := (DirichletCharacter.mulEquiv_units ℂ p).some
  let : IsCyclic (DirichletCharacter ℂ p) := e.isCyclic.mpr inferInstance
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := DirichletCharacter ℂ p)
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hp.out] at hg
  let χ := g^(orderOf g / Nat.gcd k (p-1))
  have h : orderOf χ = Nat.gcd k (p-1) := orderOf_pow_orderOf_div (orderOf_pos g).ne'
    (by rw [hg]; exact Nat.gcd_dvd_right _ _)
  have hne : χ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at h
    exact hk.ne h
  have hc := (Nat.dvd_prime hp.out).mp χ.conductor_dvd_level
  exact ⟨χ, hc.resolve_left (mt χ.eq_one_iff_conductor_eq_one.mpr hne), hne, h⟩

theorem kth_nonresidue (hz : ZetaWeights) (hd : TwistedWeights) {p k : ℕ}
    [hp : Fact p.Prime] (h : 3000 ≤ p) (hk : 1 < Nat.gcd k (p-1)) :
    ∃ l : ℕ, l.Prime ∧ (l : ℝ) ≤ (Real.log p)^2 ∧
      ∀ a : ZMod p, a^k ≠ l := by
  obtain ⟨χ,hc,hn,ho⟩ := power_character hk
  obtain ⟨l,hl,hb,he⟩ := prime_detected hz hd h χ hc hn
  have hu : IsUnit (l : ZMod p) := by
    have u : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
    have hlt : l < p := by exact_mod_cast hb.trans_lt (log_sq_below u)
    exact isUnit_iff_ne_zero.mpr (fun hz' => (Nat.not_dvd_of_pos_of_lt hl.pos hlt)
      ((ZMod.natCast_eq_zero_iff l p).mp hz'))
  refine ⟨l, hl, hb, ?_⟩
  intro a e
  apply he
  rw [← e, map_pow]
  by_cases h0 : k = 0
  · simp [h0]
  have ht : χ^k = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ Nat.gcd_dvd_left k (p-1))
  rw [← MulChar.pow_apply' χ h0, ht, MulChar.one_apply]
  exact isUnit_iff_ne_zero.mpr (fun ha => hu.ne_zero (by rw [← e, ha, zero_pow h0]))

theorem quadratic_nonresidue (hz : ZetaWeights) (hd : TwistedWeights)
    {p : ℕ} [hp : Fact p.Prime] (h : 3000 ≤ p) :
    ∃ l : ℕ, l.Prime ∧ (l : ℝ) ≤ (Real.log p)^2 ∧ legendreSym p l = -1 := by
  have ht := hp.out.odd_of_ne_two (by omega)
  have hg : 1 < Nat.gcd 2 (p-1) := by
    have h2 : 2 ∣ p-1 := by obtain ⟨t,ht⟩ := ht; omega
    rw [Nat.gcd_eq_left h2]
    decide
  obtain ⟨l,hl,hb,he⟩ := kth_nonresidue hz hd h hg
  refine ⟨l, hl, hb, (legendreSym.eq_neg_one_iff' p).mpr ?_⟩
  rintro ⟨a,ha⟩
  exact he a (by rw [sq, ha])

end EffectiveCharacterSumsAndLinnik
