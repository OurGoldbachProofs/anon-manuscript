module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import GRHSynthesis.CyclotomicZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Euler
noncomputable section
open Ideal NumberField Filter Finset Asymptotics
open scoped Topology Classical

variable (K : Type*) [Field K] [NumberField K] {s : ℂ}
local notation "J" => Ideal (𝓞 K)

def term (s : ℂ) (I : J) : ℂ := (absNorm I : ℂ) ^ (-s)

theorem term_mul (I P : J) : term K s (P * I) = term K s P * term K s I := by
  simp only [term,map_mul,Nat.cast_mul]
  simpa using Complex.mul_cpow_ofReal_nonneg
    (Nat.cast_nonneg (α := ℝ) (absNorm P)) (Nat.cast_nonneg (absNorm I)) (-s)

/- The counting estimate is the same one used in the proof of the residue
   theorem in Mathlib.NumberTheory.NumberField.DedekindZeta (Apache-2.0). -/
theorem coefficients (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ Nat.card {I : J // absNorm I = n}) s := by
  let f := fun n : ℕ => (Nat.card {I : J // absNorm I = n} : ℝ)
  have h : Tendsto (fun n => (∑ k ∈ Icc 1 n, f k) / (n:ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, f, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : J // absNorm I = 0} by simp,
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hh := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := f)
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue K)
      (by simpa using h)) (by intro; unfold f; positivity) zero_le_one hs
  simpa only [f,Complex.ofReal_natCast] using hh

theorem series (hs : 1 < s.re) :
    Summable (term K s) ∧ (∑' I, term K s I) = dedekindZeta K s := by
  let F := fun n => {I : J // absNorm I = n}
  let c : ℕ → ℂ := fun n => Nat.card (F n)
  have hc : Summable (LSeries.term c s) := coefficients K hs
  have hf (n : ℕ) : Finite (F n) := Ring.HasFiniteQuotients.finite_absNorm_eq n
  have hn : -s ≠ 0 := neg_ne_zero.mpr (by intro h; rw [h,Complex.zero_re] at hs; linarith)
  have he (n : ℕ) : LSeries.term c s n = c n * (n : ℂ)^(-s) := by
    by_cases h : n = 0
    · simp [h,LSeries.term,Complex.zero_cpow hn]
    simp [LSeries.term,h,Complex.cpow_neg,div_eq_mul_inv]
  have ht : Summable (term K s) := by
    apply Summable.of_norm
    rw [summable_partition (fun _ => norm_nonneg _) (s := fun n => {I : J | absNorm I = n})
      (fun I => ⟨absNorm I, rfl, fun _ h => Eq.symm h⟩)]
    constructor
    · intro n
      have : Finite {I : J | absNorm I = n} := hf n
      let _ : Fintype {I : J | absNorm I = n} := Fintype.ofFinite _
      exact (hasSum_fintype _).summable
    · refine hc.norm.congr fun n => ?_
      change ‖LSeries.term c s n‖ = ∑' I : F n, ‖term K s I.val‖
      let _ : Fintype (F n) := Fintype.ofFinite (F n)
      rw [he,norm_mul,tsum_fintype]
      simp only [term,show ∀ I : F n, absNorm I.val = n from fun I => I.property,
        sum_const,card_univ,nsmul_eq_mul,c,Complex.norm_natCast,Nat.card_eq_fintype_card]
  refine ⟨ht,?_⟩
  let e := Equiv.sigmaFiberEquiv (absNorm : J → ℕ)
  rw [← e.tsum_eq (term K s)]
  refine (ht.comp_injective e.injective).tsum_sigma.trans ?_
  unfold dedekindZeta LSeries
  apply tsum_congr
  intro n
  change (∑' I : F n, term K s I.val) = LSeries.term c s n
  let _ : Fintype (F n) := Fintype.ofFinite (F n)
  rw [he,tsum_fintype]
  simp only [term,show ∀ I : F n, absNorm I.val = n from fun I => I.property,
    sum_const,card_univ,nsmul_eq_mul,c,Nat.card_eq_fintype_card]

end
end GRHSynthesisV2.Euler
