module

public import GRHSynthesisV2.IdealSeries

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2
noncomputable section
open Ideal NumberField GRHSynthesis Filter Finset
open scoped Topology Classical
namespace Euler

variable (K : Type*) [Field K] [NumberField K] {s : ℂ}
local notation "J" => Ideal (𝓞 K)

def sift (s : ℂ) (S : Finset J) (I : J) : ℂ :=
  if ∀ P ∈ S, ¬ P ∣ I then term K s I else 0

theorem dominated (s : ℂ) (S : Finset J) (I : J) :
    ‖sift K s S I‖ ≤ ‖term K s I‖ := by
  unfold sift
  split <;> simp

theorem remove (hs : 1 < s.re) (S : Finset J) (hS : ∀ P ∈ S, P.IsMaximal) (P : J)
    (hp : P.IsMaximal) (hn : P ∉ S) :
    (∑' I, sift K s (insert P S) I) = (1 - term K s P) * ∑' I, sift K s S I := by
  let g := fun I : J => if P ∣ I then sift K s S I else 0
  have hi : Summable (sift K s S) := (series K hs).1.norm.of_norm_bounded (dominated K s S)
  have hg : Summable g := hi.norm.of_norm_bounded (fun I => by unfold g; split <;> simp)
  have hP := prime_of_isPrime (IsMaximal.ne_bot_of_isIntegral_int P) hp.isPrime
  have he (I : J) : g (P * I) = term K s P * sift K s S I := by
    have ha : (∀ Q ∈ S, ¬Q ∣ P * I) ↔ (∀ Q ∈ S, ¬Q ∣ I) := by
      refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd _),fun h Q hQ hd => ?_⟩
      have hq := hS Q hQ
      have hpr := prime_of_isPrime (IsMaximal.ne_bot_of_isIntegral_int Q) hq.isPrime
      rcases hpr.dvd_or_dvd hd with h'|h'
      · exact hn ((hp.eq_of_le hq.ne_top (Ideal.dvd_iff_le.mp h')).symm ▸ hQ)
      · exact h Q hQ h'
    simp only [g,ite_eq_left (dvd_mul_right P I),sift,ha,term_mul]
    split <;> simp
  have hu (I : J) : sift K s (insert P S) I = sift K s S I - g I := by
    by_cases h : P ∣ I <;> simp [g,sift,h]
  have hi' : Function.Injective fun I : J => P * I := mul_right_injective₀ hP.ne_zero
  have ht : (∑' I, g (P * I)) = ∑' I, g I := by
    apply hi'.tsum_eq
    intro I hI
    by_contra h
    exact hI (ite_eq_right (show ¬ P ∣ I from fun ⟨a,ha⟩ => h ⟨a,ha.symm⟩))
  simp_rw [hu]
  rw [hi.tsum_sub hg,← ht,sub_mul,one_mul]
  simp_rw [he,tsum_mul_left]

theorem finite_sieve (hs : 1 < s.re) (S : Finset J) (hS : ∀ P ∈ S, P.IsMaximal) :
    (∏ P ∈ S, (1 - term K s P)⁻¹) * (∑' I, sift K s S I) = dedekindZeta K s := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [sift] using (series K hs).2
  | @insert P S hn ih =>
    have hP := hS P (mem_insert_self _ _)
    have ht := fun Q hQ => hS Q (mem_insert_of_mem hQ)
    have hne : 1 - term K s P ≠ 0 := by
      apply sub_ne_zero.mpr
      have h₀ := mt (absNorm_eq_zero_iff (I := P)).mp (IsMaximal.ne_bot_of_isIntegral_int P)
      have h₁ := mt (absNorm_eq_one_iff (I := P)).mp hP.ne_top
      have h : 1 < absNorm P := by omega
      have hl : ‖term K s P‖ < 1 := by
        rw [term,Complex.norm_natCast_cpow_of_pos (by omega),Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h) (by linarith)
      exact fun e => hl.ne (e ▸ norm_one)
    rw [prod_insert hn,remove K hs S ht P hP hn,mul_comm _ (∏ _ ∈ S, _),mul_assoc,
      inv_mul_cancel_left₀ hne,ih ht]

def above (p : Nat.Primes) : Finset J :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  univ.image (fun I : primesOver (span {(p.val:ℤ)}) (𝓞 K) => I.val)

theorem mem_above (p : Nat.Primes) (I : J) :
    I ∈ above K p ↔ I.IsPrime ∧ I.LiesOver (span {(p.val:ℤ)}) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨fun h => ?_,fun h => mem_image.mpr ⟨⟨I,h⟩,mem_univ _,rfl⟩⟩
  obtain ⟨Q,_,rfl⟩ := mem_image.mp h
  exact Q.property

def region (S : Finset Nat.Primes) : Finset J := S.biUnion (above K)

theorem maximal (S : Finset Nat.Primes) (I : J) (hI : I ∈ region K S) : I.IsMaximal := by
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hI
  have h := (mem_above K p I).mp hp
  exact h.1.isMaximal (ne_bot_of_mem_primesOver
    (show span {(p.val:ℤ)} ≠ ⊥ by simp [p.property.ne_zero]) h)

theorem grouping (s : ℂ) (S : Finset Nat.Primes) :
    (∏ P ∈ region K S, (1 - term K s P)⁻¹) = ∏ p ∈ S, idealFactor K p s := by
  have hd : (S : Set Nat.Primes).PairwiseDisjoint (above K) := by
    intro p _ q _ h
    apply disjoint_left.mpr
    intro P hp hq
    have e := ((mem_above K p P).mp hp).2.over.trans ((mem_above K q P).mp hq).2.over.symm
    have he := congrArg absNorm e
    rw [absNorm_span_natCast,absNorm_span_natCast,Module.finrank_self,pow_one,pow_one] at he
    exact h (Subtype.ext he)
  rw [region,prod_biUnion hd]
  apply prod_congr rfl
  intro p _
  unfold above idealFactor
  rw [prod_image Subtype.val_injective.injOn]
  rfl

theorem sift_limit (hs : 1 < s.re) :
    Tendsto (fun S => ∑' I, sift K s (region K S) I) atTop (𝓝 1) := by
  let g := fun I : J => if I = ⊤ then (1:ℂ) else 0
  have he : (∑' I, g I) = 1 := by simp [g]
  rw [← he]
  refine tendsto_tsum_of_dominated_convergence (series K hs).1.norm ?_
    (Eventually.of_forall fun S I => dominated K s (region K S) I)
  intro I
  apply tendsto_const_nhds.congr'
  by_cases hI : I = ⊤
  · subst I
    filter_upwards with S
    have ha (P : J) (h : P ∈ region K S) : ¬ P ∣ (⊤ : J) :=
      fun hd => (maximal K S P h).ne_top (top_unique (Ideal.dvd_iff_le.mp hd))
    simp [sift,term,g]
    exact ha
  obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨p,n,_,hp,hpr,_⟩ := exists_prime_and_absNorm_eq_pow P
  let r : Nat.Primes := ⟨p,hpr⟩
  have hm : P ∈ above K r := (mem_above K r P).mpr ⟨hP.isPrime,
    (liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hpr)).mpr (by simpa using hp)⟩
  filter_upwards [eventually_ge_atTop ({r} : Finset Nat.Primes)] with S hS
  have h : P ∈ region K S := mem_biUnion.mpr ⟨r,hS (mem_singleton_self _),hm⟩
  have he' : ¬(∀ Q ∈ region K S, ¬ Q ∣ I) := fun a => a P h (Ideal.dvd_iff_le.mpr hle)
  simp [sift,g,hI,he']

end Euler

/-- Identify a convergent grouped product with the ideal-counting series. -/
theorem dedekindZeta_of_hasProd (K : Type*) [Field K] [NumberField K] {s v : ℂ}
    (hs : 1 < s.re) (h : HasProd (fun p => idealFactor K p s) v) :
    dedekindZeta K s = v := by
  have hp : Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, idealFactor K p s) atTop (𝓝 v) := h
  have ht := hp.mul (Euler.sift_limit K hs)
  rw [mul_one] at ht
  refine tendsto_nhds_unique (f := fun _ : Finset Nat.Primes => dedekindZeta K s)
    (l := atTop) tendsto_const_nhds (ht.congr' ?_)
  filter_upwards with S
  rw [← Euler.grouping]
  exact Euler.finite_sieve K hs _ (Euler.maximal K S)

end
end GRHSynthesisV2
