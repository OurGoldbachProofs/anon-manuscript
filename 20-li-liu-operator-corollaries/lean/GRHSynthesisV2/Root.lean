module

/- Adapted from GRHCanon.PrimitiveRoot and GRHSynthesis.PrimitiveRoot
   (Apache-2.0). -/
public import GRHSynthesisV2.RootRamp
public import GRHSynthesisV2.RootSharper
public import GRHCanon.PrimitiveRoot

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2
noncomputable section
open Finset GRHPillars GRHPillars.Sharp GRHCanon.RootSieve
open scoped Classical

namespace RootSieve
open ArithmeticFunction
open GRHApplications.Smooth (ramp_zero)
variable {p : ℕ} [Fact p.Prime] {X Y : ℝ}

theorem ramp_sample (hg : PrimitiveGRH) (hX : 8 ≤ X) (hL : 12 ≤ L X) (hY : X ≤ Y) (hp : (p:ℝ) ≤ Y)
    (S : Finset ℕ) : Accurate p (samples p X) S (weight X) (X + X/2)
      (1500000 * Real.sqrt X * L Y) := by
  intro χ _
  have hx : 0 ≤ X := by linarith
  have ht : (∑' n, twist χ n * ramp X X n) =
      ∑ n ∈ samples p X, twist χ n * ramp X X n := by
    refine tsum_eq_sum fun n hn => ?_
    by_cases h₀ : n = 0
    · simp [h₀,twist]
    by_cases hu : IsUnit (n : ZMod p)
    · by_cases hv : vonMangoldt n = 0
      · simp [twist, hv]
      have hh : 2*X < (n:ℝ) := (Nat.floor_lt (by positivity)).mp
        (lt_of_not_ge fun he => hn (mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h₀,he⟩,hu,hv⟩))
      rw [ramp_zero hh.le hx, mul_zero]
    · simp [twist, MulChar.map_nonunit _ hu]
  have h := le_trans (Complex.abs_re_le_norm _) (smoothed hg χ hX hL hY hp)
  rw [ht, Complex.sub_re, Complex.re_sum] at h
  have he (n : ℕ) : (twist χ n * ramp X X n).re = weight X n * (χ n).re := by
    rw [twist,ramp,← Complex.ofReal_div,Complex.mul_re,Complex.mul_re,weight]
    simp
    ring
  simp_rw [he] at h
  by_cases hχ : χ = 1 <;> simpa only [probe, hχ, ite_eq_left, ite_false, one_mul,
    zero_mul, Complex.ofReal_re, Complex.zero_re] using h

theorem prime_witness (hg : PrimitiveGRH) (hX : 8 ≤ X) (hL : 12 ≤ L X) (hY : X ≤ Y) (hp : (p:ℝ) ≤ Y)
    {D : ℝ} (hD : Level (p-1).primeFactors D)
    (herr : D *
      (1500000 * Real.sqrt X * L Y) < X + X/2) :
    ∃ r : ℕ, r.Prime ∧ IsPrimitiveRoot (r : ZMod p) (p-1) ∧ (r:ℝ) ≤ 2 * X := by
  have hx : 0 ≤ X := by linarith
  have hy : 0 < L Y := zero_lt_one.trans_le (one_L (hX.trans hY))
  obtain ⟨θ,hθ⟩ := choose_orders (p := p)
  obtain ⟨z,hf,hm,he'⟩ := hD
  obtain ⟨n,hn,he⟩ := GRHSynthesisV2.RootSieve.avoid_at hθ (fun _ hn => (mem_filter.mp hn).2.1)
    (ramp_sample hg hX hL hY hp _) (fun n _ => nonneg hx n) (by positivity)
    (by positivity) hf hm he' herr
  obtain ⟨hn,hu,hv⟩ := mem_filter.mp hn
  obtain ⟨r,k,hr,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv)
  rw [Nat.cast_pow] at hu
  refine ⟨r,hr,criterion hθ _ ((isUnit_pow_iff hk.ne').mp hu) ?_,?_⟩
  · intro a ha ha'
    apply he a ha
    rw [Nat.cast_pow, map_pow, ha', one_pow]
  · exact (Nat.cast_le.mpr ((le_self_pow₀ hr.one_le hk.ne').trans
      (mem_Ioc.mp hn).2)).trans (Nat.floor_le (by positivity))

open Real

theorem scale {k u a : ℝ} (hk : 1 ≤ k) (hu : 1 ≤ u) (ha : 10^10 ≤ a) :
    8 ≤ (a * k^3 * u)^2 ∧ 12 ≤ L ((a * k^3 * u)^2) := by
  have h : (10:ℝ)^20 ≤ (a * k^3 * u)^2 :=
    le_trans (by norm_num : (10:ℝ)^20 ≤ ((10:ℝ)^10 * 1^3 * 1)^2) (by gcongr)
  refine ⟨by linarith only [h],(le_log_iff_exp_le (by linarith only [h])).mpr ?_⟩
  rw [show (12:ℝ) = (12:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 12).trans (by linarith only [h])

end RootSieve

open RootSieve Real

/-- There is even a *prime* primitive root at the indicated scale. -/
theorem prime_primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ r : ℕ, r.Prime ∧ IsPrimitiveRoot (r : ZMod p) (p-1) ∧
      (r:ℝ) ≤ 2 * 10^24 * ((p-1).primeFactors.card + 1:ℝ)^6 * log (3 * (p:ℝ)) ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let u := log (3 * (p:ℝ))
  let k := ((p-1).primeFactors.card + 1:ℝ)
  let X := (10^12 * k^3 * u)^2
  have hu : 1 ≤ u := one_le_log (by linarith)
  have hu₀ : 0 < u := by linarith
  have hk : 1 ≤ k := by unfold k; simp
  have hk₀ : 0 < k := by linarith
  have hk' : k ≤ 3*u := by
    unfold k
    linarith [divisor_count hp u (log_le_log (by positivity) (by linarith))]
  obtain ⟨hX,hLx⟩ := RootSieve.scale hk hu (by norm_num : (10:ℝ)^10 ≤ 10^12)
  have hY : X ≤ p * X := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpY : (p:ℝ) ≤ p * X := le_mul_of_one_le_right (by positivity) (by linarith)
  have hL : L (p * X) ≤ 90 * u := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 10^3) (by norm_num : (10:ℝ)^3 ≤ 2^10)
    rw [log_pow, log_pow] at ht
    rw [L, ← mul_assoc, log_mul (by positivity) (by linarith : X ≠ 0)]
    change u + log ((10^12 * k^3 * u)^2) ≤ _
    rw [log_pow, log_mul (by positivity) hu₀.ne', log_mul (by norm_num) (by positivity),
      log_pow, log_pow]
    push_cast at ht ⊢
    linarith only [ht, hu, hk', log_two_lt_d9, log_le_sub_one_of_pos hu₀,
      log_le_sub_one_of_pos hk₀]
  have hE : 10000 * k^3 * (1500000 * sqrt X * L (p*X)) < X + X/2 := by
    calc
      _ ≤ 10000 * k^3 * (1500000 * sqrt X * (90 * u)) := by gcongr
      _ < _ := by
        unfold X
        rw [sqrt_sq (by positivity)]
        linarith only [show 0 < k^6*u^2 by positivity]
  obtain ⟨r,hr,hr',hb⟩ := GRHSynthesisV2.RootSieve.prime_witness hg hX hLx hY hpY
    (level_six fun _ hi => Nat.prime_of_mem_primeFactors hi) hE
  exact ⟨r,hr,hr',hb.trans_eq (by unfold k u; ring)⟩

namespace RootSieve

theorem least_at (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] {D : ℝ} (hd : 1 ≤ D)
    (hD : Level (p-1).primeFactors D) :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 8 * 10^12 * D^2 * log (3 * (p:ℝ))^2 := by
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let u := log (3 * (p:ℝ))
  let X := (2 * 10^6 * D * u)^2
  have hu : 1 ≤ u := one_le_log (by linarith)
  have hd₀ : 0 < D := by linarith
  have hu₀ : 0 < u := by linarith
  obtain ⟨r,_,hr,_⟩ := prime_primitive_root hg p
  let S := {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)}
  have hrS : r ∈ S := hr
  let g := sInf S
  have hg' : IsPrimitiveRoot (g : ZMod p) (p-1) := Nat.sInf_mem ⟨r,hrS⟩
  have hne := hg'.ne_zero (by have := hp.two_le; omega)
  have hpos : g ≠ 0 := by intro h; rw [h, Nat.cast_zero] at hne; contradiction
  have hmod : r % p ∈ S := by
    change IsPrimitiveRoot _ _
    rw [ZMod.natCast_mod]; exact hr
  have hg₂ := (Nat.sInf_le hmod).trans_lt (Nat.mod_lt _ hp.pos)
  have hg₄ : IsLeast S g := ⟨hg',fun _ hn => Nat.sInf_le hn⟩
  refine ⟨g,Nat.pos_of_ne_zero hpos,hg₂,hg',hg₄,?_⟩
  rw [show 8 * 10^12 * D^2 * u^2 = 2*X by unfold X; ring]
  have hbig : 10^12 ≤ X :=
    le_trans (by norm_num : (10:ℝ)^12 ≤ (2 * 10^6 * 1 * 1)^2) (by unfold X; gcongr)
  have hX : 8 ≤ X := by linarith
  have hL : 12 ≤ L X := by
    refine (le_log_iff_exp_le (by linarith : 0 < 3*X)).mpr ?_
    rw [show (12:ℝ) = (12:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 12).trans (by linarith only [hbig])
  rcases le_total X (p:ℝ) with h|h
  · have hE : D * (1500000 * sqrt X * L p) < X + X/2 := by
      change D * (1500000 * sqrt X * u) < X + X/2
      unfold X
      rw [sqrt_sq (by positivity)]
      linarith only [show 0 < D^2*u^2 by positivity]
    obtain ⟨r,_,hr,hb⟩ := GRHSynthesisV2.RootSieve.prime_witness hg hX hL h le_rfl hD hE
    exact (Nat.cast_le.mpr (hg₄.2 (show r ∈ {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)}
      from hr))).trans hb
  have hgp : (g:ℝ) ≤ p := Nat.cast_le.mpr hg₂.le
  exact hgp.trans (h.trans (by linarith only [hX]))

end RootSieve

/-- The least primitive root among natural numbers lies between 1 and p-1. -/
theorem least_primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 8 * 10^20 * ((p-1).primeFactors.card + 1:ℝ)^6 * log (3 * (p:ℝ)) ^ 2 := by
  have hk : 1 ≤ 10000 * ((p-1).primeFactors.card + 1:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by simp))
  obtain ⟨g,h₁,h₂,h₃,h₄,hg'⟩ := least_at hg p hk
    (level_six fun _ hi => Nat.prime_of_mem_primeFactors hi)
  exact ⟨g,h₁,h₂,h₃,h₄,hg'.trans_eq (by ring)⟩

/-- An alternative bound with a power strictly below six. -/
theorem least_primitive_root_sharper (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 8 * 10^36 * ((p-1).primeFactors.card + 1:ℝ)^(57/10:ℝ) *
        log (3 * (p:ℝ)) ^ 2 := by
  let k := ((p-1).primeFactors.card + 1:ℝ)
  have hk : 1 ≤ k := by unfold k; simp
  have hd : 1 ≤ 10^12 * k^(57/20:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hk (by norm_num))
  obtain ⟨g,h₁,h₂,h₃,h₄,hg'⟩ := least_at hg p hd
    (level_sharper fun _ hi => Nat.prime_of_mem_primeFactors hi)
  refine ⟨g,h₁,h₂,h₃,h₄,hg'.trans_eq ?_⟩
  rw [mul_pow,← Real.rpow_mul_natCast (by linarith : 0 ≤ k),
    show (57/20:ℝ)*↑(2:ℕ) = 57/10 by norm_num]
  unfold k
  ring

/-- Keeping the measured prime density gives a modulus-dependent bound. -/
theorem least_primitive_root_mean (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 2048 * 10^12 * ((p-1).primeFactors.card + 1:ℝ)^2 *
        exp (4 * meanCost (p-1).primeFactors) * log (3 * (p:ℝ))^2 := by
  let S := (p-1).primeFactors
  have h : 0 ≤ meanCost S :=
    sum_nonneg fun i _ => div_nonneg (log_natCast_nonneg _) (by positivity)
  have hd : 1 ≤ 16 * (S.card + 1:ℝ) * exp (2 * meanCost S) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) (one_le_exp (by positivity))
  obtain ⟨g,h₁,h₂,h₃,h₄,hg'⟩ := least_at hg p hd
    (level_mean fun _ hi => Nat.prime_of_mem_primeFactors hi)
  refine ⟨g,h₁,h₂,h₃,h₄,hg'.trans_eq ?_⟩
  rw [mul_pow,← exp_nat_mul, Nat.cast_ofNat,show 2 * (2 * meanCost S) = 4 * meanCost S by ring]
  unfold S
  ring

/-- A fourth power when the measured mean has the indicated upper bound. -/
theorem least_primitive_root_sparse (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime]
    (hs : 2 * (∑ i ∈ (p-1).primeFactors, log i / i) ≤ log ((p-1).primeFactors.card + 1:ℝ)) :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 2048 * 10^12 * ((p-1).primeFactors.card + 1:ℝ)^4 * log (3 * (p:ℝ))^2 := by
  let k := ((p-1).primeFactors.card + 1:ℝ)
  obtain ⟨g,h₁,h₂,h₃,h₄,hg'⟩ := least_primitive_root_mean hg p
  refine ⟨g,h₁,h₂,h₃,h₄,hg'.trans ?_⟩
  have he : exp (4 * meanCost (p-1).primeFactors) ≤ k^2 := by
    rw [show 4 * meanCost (p-1).primeFactors = (2:ℕ)*(2*meanCost (p-1).primeFactors)
      by push_cast; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.mpr hs).trans_eq
      (exp_log (by unfold k; positivity : 0 < k))) 2
  calc
    _ ≤ 2048 * 10^12 * k^2 * k^2 * log (3 * (p:ℝ))^2 := by gcongr
    _ = _ := by unfold k; ring

/-- An eighth-power bound involving only the modulus, also at p = 2. -/
theorem primitive_root (hg : PrimitiveGRH) (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, 1 ≤ g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p-1) ∧
      IsLeast {n : ℕ | IsPrimitiveRoot (n : ZMod p) (p-1)} g ∧
      (g:ℝ) ≤ 5832 * 10^20 * log (3 * (p:ℝ)) ^ 8 := by
  obtain ⟨g,h₁,h₂,h₃,h₄,hg'⟩ := least_primitive_root hg p
  refine ⟨g,h₁,h₂,h₃,h₄,hg'.trans ?_⟩
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  let u := log (3 * (p:ℝ))
  have hu : 1 ≤ u := one_le_log (by linarith)
  have hc : (p-1).primeFactors.card + (1:ℝ) ≤ 3*u := by
    linarith [divisor_count hp u (log_le_log (by positivity) (by linarith))]
  calc
    _ ≤ 8 * 10^20 * (3*u)^6 * u^2 := by gcongr
    _ = _ := by unfold u; ring

end
end GRHSynthesisV2
