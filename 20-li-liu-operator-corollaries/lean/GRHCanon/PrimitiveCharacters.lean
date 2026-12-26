module

public import GRHApex.PrimeGenerators

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.RootSieve
noncomputable section
open Finset GRHPillars GRHPillars.Sharp GRHApplications.Smooth
open scoped Classical

variable {p a : ℕ} {S A : Finset ℕ} {w : ℕ → ℝ} {M E : ℝ}
  {θ : ℕ → DirichletCharacter ℂ p}

def Orders (θ : ℕ → DirichletCharacter ℂ p) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, a.Prime ∧ orderOf (θ a) = a

theorem choose_orders [Fact p.Prime] :
    ∃ θ : ℕ → DirichletCharacter ℂ p, Orders θ (p-1).primeFactors := by
  let := Fintype.ofFinite (DirichletCharacter ℂ p)
  have hc : Fintype.card (DirichletCharacter ℂ p) = p-1 := by
    rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, ZMod.card_units]
  have he (a : ℕ) : ∃ χ : DirichletCharacter ℂ p,
      a ∈ (p-1).primeFactors → orderOf χ = a := by
    by_cases ha : a ∈ (p-1).primeFactors
    · let : Fact a.Prime := ⟨Nat.prime_of_mem_primeFactors ha⟩
      obtain ⟨χ,hχ⟩ := exists_prime_orderOf_dvd_card (G := DirichletCharacter ℂ p) a
        (hc.symm ▸ (Nat.mem_primeFactors.mp ha).2.1)
      exact ⟨χ,fun _ => hχ⟩
    · exact ⟨1,fun h => (ha h).elim⟩
  choose χ hχ using he
  exact ⟨χ,fun a ha => ⟨Nat.prime_of_mem_primeFactors ha,hχ a ha⟩⟩

theorem criterion [Fact p.Prime] (hθ : Orders θ (p-1).primeFactors)
    (x : ZMod p) (hu : IsUnit x) (hx : ∀ a ∈ (p-1).primeFactors, θ a x ≠ 1) :
    IsPrimitiveRoot x (p-1) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,hv'⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hv := orderOf_eq_card_of_forall_mem_powers hv'
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hv
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff u v).mp (hv' u)
  have hc : (p-1).Coprime n := by
    apply Nat.coprime_of_dvd
    intro a ha hdiv hd
    have hp : p.Prime := Fact.out
    have hmem := Nat.mem_primeFactors.mpr ⟨ha,hdiv,by have := hp.two_le; omega⟩
    apply hx a hmem
    have hd' : orderOf (θ a) ∣ n := by rw [(hθ a hmem).2]; exact hd
    rw [Units.val_pow_eq_pow_val, map_pow, ← MulChar.pow_apply_coe,
      orderOf_dvd_iff_pow_eq_one.mp hd', MulChar.one_apply_coe]
  have he : orderOf ((v ^ n : (ZMod p)ˣ) : ZMod p) = p-1 := by
    rw [orderOf_units, orderOf_pow, hv, hc.gcd_eq_one, Nat.div_one]
  exact he ▸ IsPrimitiveRoot.orderOf _

def bad (θ : ℕ → DirichletCharacter ℂ p) (a n : ℕ) : ℝ :=
  if θ a n = 1 then 1 else 0

def block (θ : ℕ → DirichletCharacter ℂ p) (a n : ℕ) : ℝ :=
  if θ a n = 1 then -1 else 1 / ((a:ℝ)-1)

def probe (A : Finset ℕ) (w : ℕ → ℝ) (ψ : DirichletCharacter ℂ p) : ℝ :=
  ∑ n ∈ A, w n * (ψ n).re

def Accurate (p : ℕ) (A S : Finset ℕ) (w : ℕ → ℝ) (M E : ℝ) : Prop :=
  ∀ ψ : DirichletCharacter ℂ p, ψ ^ (∏ i ∈ S, i) = 1 →
    |probe A w ψ - (if ψ = 1 then M else 0)| ≤ E

theorem local_fourier (χ ψ : DirichletCharacter ℂ p) (hχ : orderOf χ = a)
    (ha : a.Prime) (n : ℕ) (hu : IsUnit (n : ZMod p)) :
    ∑ j ∈ range (a-1), ((ψ * χ^(j+1)) n).re =
      -(↑a-1:ℝ) * (if χ n = 1 then -1 else 1 / ((a:ℝ)-1)) * (ψ n).re := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha.one_lt
  have he (k : ℕ) : (χ ^ k) n = (χ n)^k := MulChar.pow_apply_coe χ k hu.unit
  simp_rw [MulChar.mul_apply, he]
  rw [← Complex.re_sum, ← mul_sum]
  by_cases h : χ n = 1
  · simp [h, Complex.mul_re, Nat.cast_sub ha.one_le]
    ring
  · have hp : (χ n)^a = 1 := by
      rw [← he, ← hχ, pow_orderOf_eq_one, MulChar.one_apply hu]
    have hz : ∑ i ∈ range a, (χ n)^i = 0 := by
      rw [geom_sum_eq h, hp, sub_self, zero_div]
    conv at hz => lhs; arg 1; arg 1; rw [← Nat.sub_add_cancel ha.one_le]
    rw [sum_range_succ', pow_zero] at hz
    rw [eq_neg_of_add_eq_zero_left hz, ite_eq_right h, neg_mul, mul_one_div_cancel
      (by linarith : (a:ℝ)-1 ≠ 0)]
    simp

theorem block_bound (hθ : Orders θ (insert a S)) (ha : a ∉ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A (insert a S) w M E) :
    Accurate p A S (fun n => w n * block θ a n) 0 E := by
  intro ψ hψ
  rw [ite_self, sub_zero]
  obtain ⟨ha',hχ⟩ := hθ a (mem_insert_self _ _)
  have hcop : a.Coprime (∏ i ∈ S, i) :=
    Nat.coprime_prod_right_iff.mpr fun i hi =>
      (Nat.coprime_primes ha' (hθ i (mem_insert_of_mem hi)).1).mpr
        (by rintro rfl; exact ha hi)
  have hc : θ a ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hχ)
  have hbound (j : ℕ) (hj : j ∈ range (a-1)) :
      |probe A w (ψ * θ a ^ (j+1))| ≤ E := by
    have hh : ψ * θ a ^ (j+1) ≠ 1 := by
      intro h
      have hd : a ∣ (j+1)*(∏ i ∈ S, i) := by
        rw [← hχ, orderOf_dvd_iff_pow_eq_one, pow_mul]
        have hk := congrArg (fun x : DirichletCharacter ℂ p => x^(∏ i ∈ S, i)) h
        simpa only [mul_pow, hψ, one_mul, one_pow] using hk
      have := Nat.le_of_dvd (by omega : 0 < j+1) (hcop.dvd_of_dvd_mul_right hd)
      have := mem_range.mp hj
      omega
    have hk := hw (ψ * θ a ^ (j+1)) (by
      rw [prod_insert ha, mul_pow, pow_mul' ψ, hψ, ← pow_mul, mul_left_comm, pow_mul,
        hc, one_pow, one_pow, mul_one])
    simpa only [ite_eq_right hh, sub_zero] using hk
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hbound)
  simp only [probe] at hsum
  rw [sum_comm, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub ha'.one_le,
    Nat.cast_one] at hsum
  have he : (∑ n ∈ A, ∑ j ∈ range (a-1), w n * ((ψ * θ a ^ (j+1)) n).re) =
      -((a:ℝ)-1) * probe A (fun n => w n * block θ a n) ψ := by
    rw [probe, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_sum, local_fourier _ _ hχ ha' n (hA n hn), block]
    ring
  have hp : 0 < (a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast ha'.one_lt)
  rw [he, abs_mul, abs_neg, abs_of_pos hp] at hsum
  exact (mul_le_mul_iff_right₀ hp).mp hsum

theorem affine_bound (hθ : Orders θ (insert a S)) (ha : a ∉ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A (insert a S) w M E)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ n, f n = c - (1-c) * block θ a n) :
    Accurate p A S (fun n => w n * f n) (c * M) E := by
  intro ψ hψ
  have h₁ := hw ψ (by rw [prod_insert ha, pow_mul', hψ, one_pow])
  have h₂ := block_bound hθ ha hA hw ψ hψ
  rw [ite_self, sub_zero] at h₂
  have he : probe A (fun n => w n * f n) ψ - (if ψ = 1 then c * M else 0) =
      c * (probe A w ψ - (if ψ = 1 then M else 0)) -
        (1-c) * probe A (fun n => w n * block θ a n) ψ := by
    rw [mul_sub, sub_right_comm, mul_ite, mul_zero]
    congr 1
    simp only [probe, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [hf]; ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (sub_nonneg.mpr hc')]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hc)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hc'))).trans_eq (by ring)

theorem bad_bound (hθ : Orders θ (insert a S)) (ha : a ∉ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A (insert a S) w M E) :
    Accurate p A S (fun n => w n * bad θ a n) (1 / a * M) E := by
  have h : (1:ℝ) < a := by exact_mod_cast (hθ a (mem_insert_self _ _)).1.one_lt
  refine affine_bound hθ ha hA hw _ (by positivity) (one_div_le_one_div_of_le zero_lt_one
    h.le |>.trans_eq (by norm_num)) _ ?_
  intro n
  unfold bad block
  split
  · ring
  · have : (0:ℝ) < a-1 := by linarith
    field_simp
    ring

theorem square_bound (hθ : Orders θ (insert a S)) (ha : a ∉ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A (insert a S) w M E) :
    Accurate p A S (fun n => w n * block θ a n ^ 2) (1 / ((a:ℝ)-1) * M) E := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast (hθ a (mem_insert_self _ _)).1.two_le
  have : (0:ℝ) < a-1 := by linarith
  refine affine_bound hθ ha hA hw _ (by positivity) ((div_le_iff₀ this).mpr (by linarith)) _ ?_
  intro n
  unfold block
  split <;> ring

end
end GRHCanon.RootSieve
