import CondensedDeep.IdentityRank
import CondensedApex.ProjectionAverage

/-! Postcomposition with a uniform map to the source space samples the
open rank stratum with a constant success probability. -/

noncomputable section
namespace CondensedApex.Projection
open scoped Classical
open Module Finset

variable {q : ℕ} [Fact q.Prime]
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Fintype U]
    [Module (ZMod q) U] [Module (ZMod q) V]

def full (A : U →ₗ[ZMod q] V) : ℝ := if Function.Injective A then 1 else 0

lemma full_bounds (A : U →ₗ[ZMod q] V) : 0 ≤ full A ∧ full A ≤ 1 := by
  unfold full
  split <;> norm_num

variable [Fintype (U →ₗ[ZMod q] U)]

def density (q : ℕ) [Fact q.Prime] (U : Type) [AddCommGroup U] [Fintype U] [Module (ZMod q) U]
    [Fintype (U →ₗ[ZMod q] U)] : ℝ :=
  (∑ A : U →ₗ[ZMod q] U, full A) / Fintype.card (U →ₗ[ZMod q] U)

lemma density_bounds (hq : 3 ≤ q) :
    1/2 ≤ density q U ∧ density q U ≤ 1 := by
  have hp : 0 < (Fintype.card (U →ₗ[ZMod q] U):ℝ) := by positivity
  rw [density,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · have hc := CondensedDeep.Grass.rank_injective_count hq
      (show finrank (ZMod q) U = _ from rfl) (show finrank (ZMod q) U = _ from rfl) le_rfl
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
    unfold full
    rw [← sum_filter,sum_const]
    rw [nsmul_eq_mul,mul_one,Module.card_eq_pow_finrank (K := ZMod q)
      (V := U →ₗ[ZMod q] U),ZMod.card,Module.finrank_linearMap]
    linarith only [show (((q^(finrank (ZMod q) U * finrank (ZMod q) U):ℕ):ℝ)) ≤
      ((univ.filter fun A : U →ₗ[ZMod q] U => Function.Injective A).card:ℝ)*2
      by exact_mod_cast hc]
  rw [one_mul]
  exact (sum_le_sum (s := univ) (fun A _ => (full_bounds (A : U →ₗ[ZMod q] U)).2)).trans_eq (by simp)

variable [Fintype (V →ₗ[ZMod q] U)]

theorem full_mean (A : U →ₗ[ZMod q] V) :
    ∑ B : V →ₗ[ZMod q] U, full (B.comp A) =
      Fintype.card (V →ₗ[ZMod q] U) * (density q U * full A) := by
  by_cases hA : Function.Injective A
  · obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective A
      (LinearMap.ker_eq_bot.mpr hA)
    have hs (C : U →ₗ[ZMod q] U) :
        ∑ B : V →ₗ[ZMod q] U, full (B.comp A + C) =
          ∑ B : V →ₗ[ZMod q] U, full (B.comp A) := by
      have he (B : V →ₗ[ZMod q] U) : (B + C.comp L).comp A = B.comp A + C := by
        rw [LinearMap.add_comp,LinearMap.comp_assoc,hL,LinearMap.comp_id]
      conv_lhs => simp only [← he]
      exact Equiv.sum_comp (Equiv.addRight (C.comp L)) (fun B => full (B.comp A))
    have ht (B : V →ₗ[ZMod q] U) :
        ∑ C : U →ₗ[ZMod q] U, full (B.comp A + C) = ∑ C : U →ₗ[ZMod q] U, full C :=
      Equiv.sum_comp (Equiv.addLeft (B.comp A)) full
    have he : full A = 1 := by simp [full,hA]
    rw [he,mul_one,density,← mul_div_assoc]
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
    conv_lhs => enter [2,C]; rw [← hs C]
    rw [sum_comm]
    simp only [ht,sum_const,card_univ,nsmul_eq_mul]
  have hh (B : V →ₗ[ZMod q] U) : ¬ Function.Injective (B.comp A) :=
    fun h => hA (fun _ _ he => h (congrArg B he))
  simp only [full,hA,hh,↓reduceIte,sum_const_zero,mul_zero]

variable [Fintype (U →ₗ[ZMod q] V)]

theorem full_table (hq : 3 ≤ q) {K : ℕ} (hK : 0 < K)
    {v : ℕ} (hc : Fintype.card (U →ₗ[ZMod q] V) = q^v) :
    ∃ B : Fin (K^2) → V →ₗ[ZMod q] U, ∀ A : U →ₗ[ZMod q] V,
      |(∑ i, full ((B i).comp A)) - (K:ℝ)^2 * (density q U * full A)| ≤
        ((v:ℝ)*q+2)*K := by
  let f (A : U →ₗ[ZMod q] V) (B : V →ₗ[ZMod q] U) :=
    full (B.comp A) - density q U * full A
  have hb (A B) : |f A B| ≤ 1 := by
    obtain ⟨hl,hu⟩ := density_bounds (U := U) hq
    unfold f
    have hm : density q U * full A ≤ 1*1 :=
      mul_le_mul hu (full_bounds A).2 (full_bounds A).1 zero_le_one
    have hn := mul_nonneg (show 0 ≤ density q U by linarith) (full_bounds A).1
    exact abs_le.mpr ⟨by linarith only [(full_bounds (B.comp A)).1,hm],
      by linarith only [(full_bounds (B.comp A)).2,hn]⟩
  have hz (A) : ∑ B, f A B = 0 := by
    unfold f
    rw [sum_sub_distrib,full_mean,sum_const,card_univ,nsmul_eq_mul,sub_self]
  have hd := number_bound (show 1 ≤ (q:ℝ) by exact_mod_cast (show 1 ≤ q by omega)) v
  rw [← Nat.cast_pow,← hc] at hd
  obtain ⟨B,hB⟩ := sample hK f hb hz hd
  exact ⟨B,fun A => by simpa only [f,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_fin,Nat.cast_pow] using hB A⟩

end CondensedApex.Projection
