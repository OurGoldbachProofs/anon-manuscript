module

/- Ramp assembly and least witness adapted from GRHCanon.PrimitiveRoot (Apache-2.0). -/
public import GRHSynthesis.RootEnvelope

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open Finset GRHPillars GRHPillars.Sharp GRHCanon.RootSieve
open scoped Classical

namespace RootSieve
variable {p : ℕ} [Fact p.Prime] {X Y : ℝ}

theorem prime_witness (hg : PrimitiveGRH) (hX : 8 ≤ X) (hY : X ≤ Y) (hp : (p:ℝ) ≤ Y)
    {z : ℝ} (hz : 90 ≤ z) (hc : 1000 * ((p-1).primeFactors.card:ℝ) ≤ Real.exp (z-36))
    (herr : ((p-1).primeFactors.card + 1:ℝ) * Real.exp z ^ 2 *
      (4 * 10^15 * Real.sqrt X * L Y) < X + X/2) :
    ∃ r : ℕ, r.Prime ∧ IsPrimitiveRoot (r : ZMod p) (p-1) ∧ (r:ℝ) ≤ 2 * X := by
  have hx : 0 ≤ X := by linarith
  have hy : 0 < L Y := zero_lt_one.trans_le (one_L (hX.trans hY))
  obtain ⟨θ,hθ⟩ := choose_orders (p := p)
  obtain ⟨n,hn,he⟩ := GRHSynthesis.RootSieve.avoid hθ (fun _ hn => (mem_filter.mp hn).2.1)
    (sample_bound hg hX hY hp _) (fun n _ => nonneg hx n) (by positivity)
    (by positivity) hz hc herr
  obtain ⟨hn,hu,hv⟩ := mem_filter.mp hn
  obtain ⟨r,k,hr,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv)
  rw [Nat.cast_pow] at hu
  refine ⟨r,hr,criterion hθ _ ((isUnit_pow_iff hk.ne').mp hu) ?_,?_⟩
  · intro a ha ha'
    apply he a ha
    rw [Nat.cast_pow, map_pow, ha', one_pow]
  · exact (Nat.cast_le.mpr ((le_self_pow₀ hr.one_le hk.ne').trans
      (mem_Ioc.mp hn).2)).trans (Nat.floor_le (by positivity))

theorem exp_bounds : 1000 ≤ Real.exp (90-36) ∧ Real.exp 90 ≤ 10^40 := by
  have he : Real.exp 9 ≤ 10^4 := by
    rw [show (9:ℝ) = (9:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 2.72 by linarith [Real.exp_one_lt_d9]) 9).trans (by norm_num)
  constructor
  · rw [show (90:ℝ)-36 = (3:ℕ)*(18:ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (1000:ℝ) ≤ (18+1)^3)
      (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 18) 3)
  · rw [show (90:ℝ) = (10:ℕ)*(9:ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he 10).trans_eq (by rw [← pow_mul])

end RootSieve

open RootSieve Real

/-- There is even a *prime* primitive root at the indicated scale. -/
theorem prime_primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ r : ℕ, r.Prime ∧ IsPrimitiveRoot (r : ZMod p) (p-1) ∧
      (r:ℝ) ≤ 2 * 10^200 * ((p-1).primeFactors.card + 1:ℝ)^6 * log (3 * (p:ℝ)) ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let u := log (3 * (p:ℝ))
  let k := ((p-1).primeFactors.card + 1:ℝ)
  let X := (10^100 * k^3 * u)^2
  let z := 90 + log k
  have hu : 1 ≤ u := one_le_log (by linarith)
  have hu₀ : 0 < u := by linarith
  have hk : 1 ≤ k := by unfold k; simp
  have hk₀ : 0 < k := by linarith
  have hk' : k ≤ 3*u := by
    unfold k
    linarith [divisor_count hp u (log_le_log (by positivity) (by linarith))]
  have hX : 8 ≤ X :=
    le_trans (by norm_num : (8:ℝ) ≤ (10^100 * (1:ℝ)^3 * 1)^2) (by unfold X; gcongr)
  have hY : X ≤ p * X := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpY : (p:ℝ) ≤ p * X := le_mul_of_one_le_right (by positivity) (by linarith)
  have hL : L (p * X) ≤ 1500 * u := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 10^3) (by norm_num : (10:ℝ)^3 ≤ 2^10)
    rw [log_pow, log_pow] at ht
    rw [L, ← mul_assoc, log_mul (by positivity) (by linarith : X ≠ 0)]
    change u + log ((10^100 * k^3 * u)^2) ≤ _
    rw [log_pow, log_mul (by positivity) hu₀.ne', log_mul (by norm_num) (by positivity),
      log_pow, log_pow]
    push_cast at ht ⊢
    linarith only [ht, hu, hk', log_two_lt_d9, log_le_sub_one_of_pos hu₀,
      log_le_sub_one_of_pos hk₀]
  have hz : 90 ≤ z := le_add_of_nonneg_right (log_nonneg hk)
  have he : exp z = exp 90 * k := by rw [show z = 90 + log k from rfl, exp_add, exp_log hk₀]
  have hc : 1000 * ((p-1).primeFactors.card:ℝ) ≤ exp (z-36) := by
    rw [show z-36 = 90-36+log k by unfold z; ring,exp_add,exp_log hk₀]
    exact mul_le_mul GRHSynthesis.RootSieve.exp_bounds.1 (by unfold k; linarith) (by positivity) (exp_pos _).le
  have he' : exp z ≤ 10^40 * k := he.le.trans (mul_le_mul_of_nonneg_right GRHSynthesis.RootSieve.exp_bounds.2 hk₀.le)
  have hE : k * exp z ^ 2 * (4 * 10^15 * sqrt X * L (p * X)) < X + X/2 := by
    have hh : 0 < L (p*X) := zero_lt_one.trans_le (one_L (hX.trans hY))
    calc
      _ ≤ k * (10^40*k)^2 * (4 * 10^15 * sqrt X * (1500*u)) := by gcongr
      _ < _ := by
        unfold X
        rw [sqrt_sq (by positivity)]
        linarith only [show 0 < k^6*u^2 by positivity]
  obtain ⟨r,hr,hr',hb⟩ := GRHSynthesis.RootSieve.prime_witness hg hX hY hpY hz hc hE
  exact ⟨r,hr,hr',hb.trans_eq (by unfold X k u; ring)⟩

/-- The least primitive root among natural numbers lies between 1 and p-1. -/
theorem least_primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 2 * 10^200 * ((p-1).primeFactors.card + 1:ℝ)^6 * log (3 * (p:ℝ)) ^ 2 := by
  obtain ⟨r,_,hr,hb⟩ := prime_primitive_root hg p
  let S := {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)}
  have hrS : r ∈ S := hr
  let g := sInf S
  have hg' : IsPrimitiveRoot (g : ZMod p) (p-1) := Nat.sInf_mem ⟨r,hrS⟩
  have hp : p.Prime := Fact.out
  have hne := hg'.ne_zero (by have := hp.two_le; omega)
  have hpos : g ≠ 0 := by intro h; rw [h, Nat.cast_zero] at hne; contradiction
  have hmod : r % p ∈ S := by
    change IsPrimitiveRoot _ _
    rw [ZMod.natCast_mod]; exact hr
  exact ⟨g,Nat.pos_of_ne_zero hpos,(Nat.sInf_le hmod).trans_lt (Nat.mod_lt _ hp.pos),
    hg',⟨hg',fun _ hn => Nat.sInf_le hn⟩,(Nat.cast_le.mpr (Nat.sInf_le hrS)).trans hb⟩

/-- An eighth-power bound involving only the modulus, also at p = 2. -/
theorem primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 1458 * 10^200 * log (3 * (p:ℝ)) ^ 8 := by
  obtain ⟨g,h₁,h₂,h₃,h₄,hg'⟩ := least_primitive_root hg p
  refine ⟨g,h₁,h₂,h₃,h₄,hg'.trans ?_⟩
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let u := log (3 * (p:ℝ))
  have hu : 1 ≤ u := one_le_log (by linarith)
  have hc : (p-1).primeFactors.card + (1:ℝ) ≤ 3*u := by
    linarith [divisor_count hp u (log_le_log (by positivity) (by linarith))]
  calc
    _ ≤ 2 * 10^200 * (3*u)^6 * u^2 := by gcongr
    _ = _ := by unfold u; ring

end
end GRHSynthesis
